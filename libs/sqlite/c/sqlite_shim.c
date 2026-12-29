#include <sqlite3.h>

#include <math.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Xylem Reusable SQLite Backend (`libs/sqlite`)
 * Backed by system `libsqlite3`. Thread-safe slot tables, WAL + busy_timeout
 * defaults, parameterized prepared statements, exact-size text/blob column
 * reads (no fixed truncation cap), zero C->Xylem callbacks.
 * ============================================================================ */

typedef struct {
    const uint8_t *ptr;
    int64_t len;
} XyStrSlice;

typedef struct {
    const uint8_t *ptr;
    int64_t len;
} XyByteView;

typedef struct {
    uint8_t *ptr;
    int64_t len;
} XyMutByteView;

#define XY_SQL_MAX_DBS 128
#define XY_SQL_MAX_STMTS 512

typedef struct {
    sqlite3 *db;
} XySqlDb;

typedef struct {
    sqlite3_stmt *stmt;
} XySqlStmt;

static pthread_mutex_t g_xy_sql_mu = PTHREAD_MUTEX_INITIALIZER;
static XySqlDb *g_xy_sql_dbs[XY_SQL_MAX_DBS];
static XySqlStmt *g_xy_sql_stmts[XY_SQL_MAX_STMTS];
static _Thread_local char g_tls_sql_err[512];

static void xy_sql_set_tls_err(const char *msg) {
    if (!msg) {
        g_tls_sql_err[0] = '\0';
        return;
    }
    snprintf(g_tls_sql_err, sizeof(g_tls_sql_err), "%s", msg);
}

static bool xy_sql_has_nul(const uint8_t *p, int64_t len) {
    if (len < 0) return true;
    return (len > 0) && (memchr(p, '\0', (size_t)len) != NULL);
}

static XySqlDb *xy_sql_get_db(int64_t h) {
    if (h <= 0 || h > XY_SQL_MAX_DBS) return NULL;
    pthread_mutex_lock(&g_xy_sql_mu);
    XySqlDb *d = g_xy_sql_dbs[h - 1];
    pthread_mutex_unlock(&g_xy_sql_mu);
    return d;
}

static XySqlStmt *xy_sql_get_stmt(int64_t h) {
    if (h <= 0 || h > XY_SQL_MAX_STMTS) return NULL;
    pthread_mutex_lock(&g_xy_sql_mu);
    XySqlStmt *s = g_xy_sql_stmts[h - 1];
    pthread_mutex_unlock(&g_xy_sql_mu);
    return s;
}

/* flags: 0 = read/write/create (default, WAL on disk), 1 = read-only */
int64_t xy_sql_open(XyStrSlice path, int64_t flags) {
    if (path.len <= 0 || xy_sql_has_nul(path.ptr, path.len)) {
        xy_sql_set_tls_err("invalid SQLite database path");
        return -SQLITE_MISUSE;
    }
    char *cpath = (char *)malloc((size_t)path.len + 1);
    if (!cpath) {
        xy_sql_set_tls_err("out of memory");
        return -SQLITE_NOMEM;
    }
    memcpy(cpath, path.ptr, (size_t)path.len);
    cpath[path.len] = '\0';

    int sflags = (flags == 1)
        ? (SQLITE_OPEN_READONLY | SQLITE_OPEN_FULLMUTEX)
        : (SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_FULLMUTEX);

    sqlite3 *raw = NULL;
    int rc = sqlite3_open_v2(cpath, &raw, sflags, NULL);
    bool is_mem = (strcmp(cpath, ":memory:") == 0);
    free(cpath);

    if (rc != SQLITE_OK) {
        xy_sql_set_tls_err(raw ? sqlite3_errmsg(raw) : sqlite3_errstr(rc));
        if (raw) (void)sqlite3_close_v2(raw);
        return -(int64_t)rc;
    }

    (void)sqlite3_busy_timeout(raw, 5000);
    (void)sqlite3_exec(raw, "PRAGMA foreign_keys = ON;", NULL, NULL, NULL);
    if (flags == 0 && !is_mem) {
        (void)sqlite3_exec(raw, "PRAGMA journal_mode = WAL;", NULL, NULL, NULL);
    }

    XySqlDb *d = (XySqlDb *)calloc(1, sizeof(XySqlDb));
    if (!d) {
        (void)sqlite3_close_v2(raw);
        xy_sql_set_tls_err("out of memory");
        return -SQLITE_NOMEM;
    }
    d->db = raw;

    int64_t slot_id = -SQLITE_FULL;
    pthread_mutex_lock(&g_xy_sql_mu);
    for (int i = 0; i < XY_SQL_MAX_DBS; i++) {
        if (g_xy_sql_dbs[i] == NULL) {
            g_xy_sql_dbs[i] = d;
            slot_id = (int64_t)(i + 1);
            break;
        }
    }
    pthread_mutex_unlock(&g_xy_sql_mu);
    if (slot_id < 0) {
        (void)sqlite3_close_v2(raw);
        free(d);
        xy_sql_set_tls_err("too many open SQLite databases");
    }
    return slot_id;
}

void xy_sql_close(int64_t db_h) {
    if (db_h <= 0 || db_h > XY_SQL_MAX_DBS) return;
    pthread_mutex_lock(&g_xy_sql_mu);
    XySqlDb *d = g_xy_sql_dbs[db_h - 1];
    g_xy_sql_dbs[db_h - 1] = NULL;
    pthread_mutex_unlock(&g_xy_sql_mu);
    if (d) {
        if (d->db) {
            (void)sqlite3_close_v2(d->db);
        }
        free(d);
    }
}

int64_t xy_sql_last_error(int64_t db_h, XyMutByteView out_buf) {
    if (out_buf.len <= 0) return 0;
    const char *msg = g_tls_sql_err;
    if (db_h > 0) {
        XySqlDb *d = xy_sql_get_db(db_h);
        if (d && d->db) {
            msg = sqlite3_errmsg(d->db);
        }
    }
    if (!msg) msg = "sqlite error";
    size_t len = strlen(msg);
    if (len > (size_t)out_buf.len) {
        len = (size_t)out_buf.len;
    }
    if (len > 0) {
        memcpy(out_buf.ptr, msg, len);
    }
    return (int64_t)len;
}

int64_t xy_sql_exec(int64_t db_h, XyStrSlice sql) {
    XySqlDb *d = xy_sql_get_db(db_h);
    if (!d || !d->db || sql.len < 0 || xy_sql_has_nul(sql.ptr, sql.len)) {
        xy_sql_set_tls_err("invalid SQL string or closed database");
        return SQLITE_MISUSE;
    }
    char *csql = (char *)malloc((size_t)sql.len + 1);
    if (!csql) return SQLITE_NOMEM;
    if (sql.len > 0) {
        memcpy(csql, sql.ptr, (size_t)sql.len);
    }
    csql[sql.len] = '\0';
    char *errmsg = NULL;
    int rc = sqlite3_exec(d->db, csql, NULL, NULL, &errmsg);
    free(csql);
    if (errmsg) {
        xy_sql_set_tls_err(errmsg);
        sqlite3_free(errmsg);
    }
    return (int64_t)rc;
}

int64_t xy_sql_last_insert_rowid(int64_t db_h) {
    XySqlDb *d = xy_sql_get_db(db_h);
    if (!d || !d->db) return 0;
    return (int64_t)sqlite3_last_insert_rowid(d->db);
}

int64_t xy_sql_changes(int64_t db_h) {
    XySqlDb *d = xy_sql_get_db(db_h);
    if (!d || !d->db) return 0;
    return (int64_t)sqlite3_changes(d->db);
}

int64_t xy_sql_prepare(int64_t db_h, XyStrSlice sql) {
    XySqlDb *d = xy_sql_get_db(db_h);
    if (!d || !d->db || sql.len <= 0 || sql.len > INT32_MAX || xy_sql_has_nul(sql.ptr, sql.len)) {
        xy_sql_set_tls_err("invalid SQL string or closed database");
        return -SQLITE_MISUSE;
    }
    sqlite3_stmt *raw = NULL;
    int rc = sqlite3_prepare_v2(d->db, (const char *)sql.ptr, (int)sql.len, &raw, NULL);
    if (rc != SQLITE_OK || !raw) {
        xy_sql_set_tls_err(sqlite3_errmsg(d->db));
        if (raw) (void)sqlite3_finalize(raw);
        return -(int64_t)(rc != SQLITE_OK ? rc : SQLITE_ERROR);
    }

    XySqlStmt *s = (XySqlStmt *)calloc(1, sizeof(XySqlStmt));
    if (!s) {
        (void)sqlite3_finalize(raw);
        return -SQLITE_NOMEM;
    }
    s->stmt = raw;

    int64_t slot_id = -SQLITE_FULL;
    pthread_mutex_lock(&g_xy_sql_mu);
    for (int i = 0; i < XY_SQL_MAX_STMTS; i++) {
        if (g_xy_sql_stmts[i] == NULL) {
            g_xy_sql_stmts[i] = s;
            slot_id = (int64_t)(i + 1);
            break;
        }
    }
    pthread_mutex_unlock(&g_xy_sql_mu);
    if (slot_id < 0) {
        (void)sqlite3_finalize(raw);
        free(s);
        xy_sql_set_tls_err("too many open SQLite prepared statements");
    }
    return slot_id;
}

void xy_sql_stmt_finalize(int64_t stmt_h) {
    if (stmt_h <= 0 || stmt_h > XY_SQL_MAX_STMTS) return;
    pthread_mutex_lock(&g_xy_sql_mu);
    XySqlStmt *s = g_xy_sql_stmts[stmt_h - 1];
    g_xy_sql_stmts[stmt_h - 1] = NULL;
    pthread_mutex_unlock(&g_xy_sql_mu);
    if (s) {
        if (s->stmt) {
            (void)sqlite3_finalize(s->stmt);
        }
        free(s);
    }
}

int64_t xy_sql_stmt_reset(int64_t stmt_h) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt) return SQLITE_MISUSE;
    int rc = sqlite3_reset(s->stmt);
    (void)sqlite3_clear_bindings(s->stmt);
    return (int64_t)rc;
}

int64_t xy_sql_bind_null(int64_t stmt_h, int64_t idx) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || idx <= 0 || idx > INT32_MAX) return SQLITE_MISUSE;
    return (int64_t)sqlite3_bind_null(s->stmt, (int)idx);
}

int64_t xy_sql_bind_int(int64_t stmt_h, int64_t idx, int64_t val) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || idx <= 0 || idx > INT32_MAX) return SQLITE_MISUSE;
    return (int64_t)sqlite3_bind_int64(s->stmt, (int)idx, (sqlite3_int64)val);
}

int64_t xy_sql_bind_float(int64_t stmt_h, int64_t idx, double val) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || idx <= 0 || idx > INT32_MAX) return SQLITE_MISUSE;
    return (int64_t)sqlite3_bind_double(s->stmt, (int)idx, val);
}

int64_t xy_sql_bind_text(int64_t stmt_h, int64_t idx, XyStrSlice val) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || idx <= 0 || idx > INT32_MAX || val.len < 0) return SQLITE_MISUSE;
    const char *ptr = (val.len > 0) ? (const char *)val.ptr : "";
    return (int64_t)sqlite3_bind_text64(s->stmt, (int)idx, ptr, (sqlite3_uint64)val.len, SQLITE_TRANSIENT, SQLITE_UTF8);
}

int64_t xy_sql_bind_blob(int64_t stmt_h, int64_t idx, XyByteView val) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || idx <= 0 || idx > INT32_MAX || val.len < 0) return SQLITE_MISUSE;
    const void *ptr = (val.len > 0) ? (const void *)val.ptr : (const void *)"";
    return (int64_t)sqlite3_bind_blob64(s->stmt, (int)idx, ptr, (sqlite3_uint64)val.len, SQLITE_TRANSIENT);
}

/* Returns: 1 = SQLITE_ROW, 0 = SQLITE_DONE, < 0 = -SQLITE_ERR */
int64_t xy_sql_step(int64_t stmt_h) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt) return -SQLITE_MISUSE;
    int rc = sqlite3_step(s->stmt);
    if (rc == SQLITE_ROW) return 1;
    if (rc == SQLITE_DONE) return 0;
    return -(int64_t)rc;
}

int64_t xy_sql_col_count(int64_t stmt_h) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt) return 0;
    return (int64_t)sqlite3_column_count(s->stmt);
}

/* 1=INT, 2=FLOAT, 3=TEXT, 4=BLOB, 5=NULL */
int64_t xy_sql_col_type(int64_t stmt_h, int64_t col) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || col < 0 || col > INT32_MAX) return SQLITE_NULL;
    return (int64_t)sqlite3_column_type(s->stmt, (int)col);
}

int64_t xy_sql_col_name(int64_t stmt_h, int64_t col, XyMutByteView out_buf) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || col < 0 || col > INT32_MAX || out_buf.len <= 0) return 0;
    const char *nm = sqlite3_column_name(s->stmt, (int)col);
    if (!nm) return 0;
    size_t len = strlen(nm);
    if (len > (size_t)out_buf.len) len = (size_t)out_buf.len;
    if (len > 0) memcpy(out_buf.ptr, nm, len);
    return (int64_t)len;
}

int64_t xy_sql_col_int(int64_t stmt_h, int64_t col) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || col < 0 || col > INT32_MAX) return 0;
    return (int64_t)sqlite3_column_int64(s->stmt, (int)col);
}

double xy_sql_col_float(int64_t stmt_h, int64_t col) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || col < 0 || col > INT32_MAX) return 0.0;
    double v = sqlite3_column_double(s->stmt, (int)col);
    return isfinite(v) ? v : 0.0;
}

int64_t xy_sql_col_bytes_len(int64_t stmt_h, int64_t col) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || col < 0 || col > INT32_MAX) return 0;
    return (int64_t)sqlite3_column_bytes(s->stmt, (int)col);
}

int64_t xy_sql_col_bytes(int64_t stmt_h, int64_t col, XyMutByteView out_buf) {
    XySqlStmt *s = xy_sql_get_stmt(stmt_h);
    if (!s || !s->stmt || col < 0 || col > INT32_MAX || out_buf.len <= 0) return 0;
    int64_t n = (int64_t)sqlite3_column_bytes(s->stmt, (int)col);
    if (n <= 0) return 0;
    const void *src = sqlite3_column_blob(s->stmt, (int)col);
    if (!src) return 0;
    if (n > out_buf.len) n = out_buf.len;
    memcpy(out_buf.ptr, src, (size_t)n);
    return n;
}
