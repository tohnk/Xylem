#include <curl/curl.h>

#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ============================================================================
 * Xylem Reusable HTTP/HTTPS Streaming Client Backend (`libs/net`)
 * Backed by system `libcurl` (`curl_multi` non-blocking pull architecture).
 * Zero C->Xylem callbacks, thread-safe slot table, TLS verification enabled
 * by default, automatic TCP backpressure, and mid-stream cancellation support.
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

#define XY_NET_MAX_STREAMS 256
#define XY_NET_MAX_HDR_BYTES (256 * 1024)

typedef struct {
    CURLM *multi;
    CURL *easy;
    struct curl_slist *req_headers;
    uint8_t *req_body;
    size_t req_body_len;
    char *method;
    char *url;
    char *ca_bundle;
    uint8_t *buf;
    size_t head;
    size_t len;
    size_t cap;
    uint8_t *hdr_buf;
    size_t hdr_len;
    size_t hdr_cap;
    bool started;
    bool headers_done;
    bool done;
    bool oom;
    long cur_hdr_status;
    long status_code;
    CURLcode final_code;
    char err_msg[CURL_ERROR_SIZE];
    pthread_mutex_t mu;
} XyNetStream;

static pthread_once_t g_xy_curl_once = PTHREAD_ONCE_INIT;
static pthread_mutex_t g_xy_net_table_mu = PTHREAD_MUTEX_INITIALIZER;
static XyNetStream *g_xy_net_slots[XY_NET_MAX_STREAMS];

static void xy_curl_global_init_fn(void) {
    (void)curl_global_init(CURL_GLOBAL_DEFAULT);
}

static int64_t xy_net_now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0;
    }
    return (int64_t)ts.tv_sec * 1000LL + (int64_t)(ts.tv_nsec / 1000000LL);
}

static bool xy_net_has_ctl_or_nul(const uint8_t *p, int64_t len, bool reject_crlf) {
    if (len < 0) return true;
    for (int64_t i = 0; i < len; i++) {
        uint8_t b = p[i];
        if (b == 0) return true;
        if (reject_crlf && (b == '\r' || b == '\n')) return true;
    }
    return false;
}

static size_t xy_net_write_cb(char *ptr, size_t size, size_t nmemb, void *userdata) {
    XyNetStream *s = (XyNetStream *)userdata;
    s->headers_done = true;
    if (size == 0 || nmemb == 0) return 0;
    if (nmemb > SIZE_MAX / size) {
        s->oom = true;
        return 0;
    }
    size_t n = size * nmemb;
    if (s->len == 0) {
        s->head = 0;
    }
    if (s->head > 0 && s->head + s->len + n > s->cap) {
        memmove(s->buf, s->buf + s->head, s->len);
        s->head = 0;
    }
    if (s->head + s->len + n > s->cap) {
        size_t need = s->len + n;
        size_t ncap = (s->cap == 0) ? 16384 : s->cap;
        while (ncap < need) {
            if (ncap > SIZE_MAX / 2) {
                ncap = need;
                break;
            }
            ncap *= 2;
        }
        uint8_t *nb = (uint8_t *)realloc(s->buf, ncap);
        if (!nb) {
            s->oom = true;
            return 0;
        }
        s->buf = nb;
        s->cap = ncap;
    }
    memcpy(s->buf + s->head + s->len, ptr, n);
    s->len += n;
    return n;
}

static size_t xy_net_header_cb(char *buffer, size_t size, size_t nitems, void *userdata) {
    XyNetStream *s = (XyNetStream *)userdata;
    if (size == 0 || nitems == 0) return 0;
    if (nitems > SIZE_MAX / size) return 0;
    size_t n = size * nitems;

    /* Reset accumulated headers on each new HTTP status line (e.g. after 1xx/3xx). */
    if (n >= 5 && memcmp(buffer, "HTTP/", 5) == 0) {
        s->hdr_len = 0;
        s->cur_hdr_status = 0;
        size_t i = 5;
        while (i < n && buffer[i] != ' ' && buffer[i] != '\t') i++;
        while (i < n && (buffer[i] == ' ' || buffer[i] == '\t')) i++;
        long code = 0;
        int digits = 0;
        while (i < n && buffer[i] >= '0' && buffer[i] <= '9' && digits < 3) {
            code = code * 10 + (buffer[i] - '0');
            digits++;
            i++;
        }
        if (digits == 3) {
            s->cur_hdr_status = code;
        }
        return n;
    }
    /* Strip trailing CR/LF; empty separator line marks end of a response header block. */
    size_t clean = n;
    while (clean > 0 && (buffer[clean - 1] == '\r' || buffer[clean - 1] == '\n')) {
        clean--;
    }
    if (clean == 0) {
        if (s->cur_hdr_status >= 200) {
            s->status_code = s->cur_hdr_status;
            s->headers_done = true;
        }
        return n;
    }
    if (s->hdr_len + clean + 1 > XY_NET_MAX_HDR_BYTES) {
        return n;
    }
    if (s->hdr_len + clean + 1 > s->hdr_cap) {
        size_t need = s->hdr_len + clean + 1;
        size_t ncap = (s->hdr_cap == 0) ? 4096 : s->hdr_cap;
        while (ncap < need) {
            ncap *= 2;
        }
        uint8_t *nb = (uint8_t *)realloc(s->hdr_buf, ncap);
        if (!nb) {
            return n;
        }
        s->hdr_buf = nb;
        s->hdr_cap = ncap;
    }
    memcpy(s->hdr_buf + s->hdr_len, buffer, clean);
    s->hdr_buf[s->hdr_len + clean] = '\n';
    s->hdr_len += clean + 1;
    return n;
}

static XyNetStream *xy_net_get_stream(int64_t handle) {
    if (handle <= 0 || handle > XY_NET_MAX_STREAMS) {
        return NULL;
    }
    pthread_mutex_lock(&g_xy_net_table_mu);
    XyNetStream *s = g_xy_net_slots[handle - 1];
    pthread_mutex_unlock(&g_xy_net_table_mu);
    return s;
}

static void xy_net_destroy_stream(XyNetStream *s) {
    if (!s) return;
    if (s->multi && s->easy) {
        if (s->started) {
            (void)curl_multi_remove_handle(s->multi, s->easy);
        }
    }
    if (s->easy) curl_easy_cleanup(s->easy);
    if (s->multi) curl_multi_cleanup(s->multi);
    if (s->req_headers) curl_slist_free_all(s->req_headers);
    free(s->req_body);
    free(s->method);
    free(s->url);
    free(s->ca_bundle);
    free(s->buf);
    free(s->hdr_buf);
    pthread_mutex_destroy(&s->mu);
    free(s);
}

int64_t xy_net_stream_new(XyStrSlice method, XyStrSlice url, int64_t connect_timeout_ms) {
    pthread_once(&g_xy_curl_once, xy_curl_global_init_fn);
    if (method.len <= 0 || url.len <= 0) return -1;
    if (xy_net_has_ctl_or_nul(method.ptr, method.len, true)) return -1;
    if (xy_net_has_ctl_or_nul(url.ptr, url.len, true)) return -1;

    XyNetStream *s = (XyNetStream *)calloc(1, sizeof(XyNetStream));
    if (!s) return -2;
    pthread_mutex_init(&s->mu, NULL);
    s->multi = curl_multi_init();
    s->easy = curl_easy_init();
    s->method = (char *)malloc((size_t)method.len + 1);
    s->url = (char *)malloc((size_t)url.len + 1);
    if (!s->multi || !s->easy || !s->method || !s->url) {
        xy_net_destroy_stream(s);
        return -2;
    }
    memcpy(s->method, method.ptr, (size_t)method.len);
    s->method[method.len] = '\0';
    memcpy(s->url, url.ptr, (size_t)url.len);
    s->url[url.len] = '\0';

    (void)curl_easy_setopt(s->easy, CURLOPT_ERRORBUFFER, s->err_msg);
    (void)curl_easy_setopt(s->easy, CURLOPT_URL, s->url);
    (void)curl_easy_setopt(s->easy, CURLOPT_CUSTOMREQUEST, s->method);
    /* Do NOT follow redirects automatically: libcurl does not strip custom headers
       such as `x-api-key` on cross-host redirects. Callers inspect 3xx + `Location`. */
    (void)curl_easy_setopt(s->easy, CURLOPT_FOLLOWLOCATION, 0L);
    (void)curl_easy_setopt(s->easy, CURLOPT_SSL_VERIFYPEER, 1L);
    (void)curl_easy_setopt(s->easy, CURLOPT_SSL_VERIFYHOST, 2L);
    (void)curl_easy_setopt(s->easy, CURLOPT_NOSIGNAL, 1L);
    (void)curl_easy_setopt(s->easy, CURLOPT_WRITEFUNCTION, xy_net_write_cb);
    (void)curl_easy_setopt(s->easy, CURLOPT_WRITEDATA, s);
    (void)curl_easy_setopt(s->easy, CURLOPT_HEADERFUNCTION, xy_net_header_cb);
    (void)curl_easy_setopt(s->easy, CURLOPT_HEADERDATA, s);
    if (connect_timeout_ms > 0) {
        (void)curl_easy_setopt(s->easy, CURLOPT_CONNECTTIMEOUT_MS, (long)connect_timeout_ms);
    }

    int64_t slot_id = -3;
    pthread_mutex_lock(&g_xy_net_table_mu);
    for (int i = 0; i < XY_NET_MAX_STREAMS; i++) {
        if (g_xy_net_slots[i] == NULL) {
            g_xy_net_slots[i] = s;
            slot_id = (int64_t)(i + 1);
            break;
        }
    }
    pthread_mutex_unlock(&g_xy_net_table_mu);
    if (slot_id < 0) {
        xy_net_destroy_stream(s);
    }
    return slot_id;
}

int64_t xy_net_stream_add_header(int64_t handle, XyStrSlice name, XyStrSlice value) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s || name.len <= 0 || value.len < 0) return -1;
    if (xy_net_has_ctl_or_nul(name.ptr, name.len, true)) return -1;
    if (xy_net_has_ctl_or_nul(value.ptr, value.len, true)) return -1;

    pthread_mutex_lock(&s->mu);
    if (s->started) {
        pthread_mutex_unlock(&s->mu);
        return -1;
    }
    size_t total = (size_t)name.len + 2 + (size_t)value.len + 1;
    char *line = (char *)malloc(total);
    if (!line) {
        pthread_mutex_unlock(&s->mu);
        return -2;
    }
    memcpy(line, name.ptr, (size_t)name.len);
    line[name.len] = ':';
    line[name.len + 1] = ' ';
    if (value.len > 0) {
        memcpy(line + name.len + 2, value.ptr, (size_t)value.len);
    }
    line[name.len + 2 + value.len] = '\0';
    struct curl_slist *next = curl_slist_append(s->req_headers, line);
    free(line);
    if (!next) {
        pthread_mutex_unlock(&s->mu);
        return -2;
    }
    s->req_headers = next;
    pthread_mutex_unlock(&s->mu);
    return 0;
}

int64_t xy_net_stream_set_body(int64_t handle, XyByteView body) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s || body.len < 0) return -1;
    pthread_mutex_lock(&s->mu);
    if (s->started) {
        pthread_mutex_unlock(&s->mu);
        return -1;
    }
    free(s->req_body);
    s->req_body = NULL;
    s->req_body_len = 0;
    if (body.len > 0) {
        s->req_body = (uint8_t *)malloc((size_t)body.len);
        if (!s->req_body) {
            pthread_mutex_unlock(&s->mu);
            return -2;
        }
        memcpy(s->req_body, body.ptr, (size_t)body.len);
        s->req_body_len = (size_t)body.len;
        (void)curl_easy_setopt(s->easy, CURLOPT_POSTFIELDS, (const char *)s->req_body);
        (void)curl_easy_setopt(s->easy, CURLOPT_POSTFIELDSIZE_LARGE, (curl_off_t)s->req_body_len);
    }
    pthread_mutex_unlock(&s->mu);
    return 0;
}

int64_t xy_net_stream_set_ca_bundle(int64_t handle, XyStrSlice ca_path) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s || ca_path.len <= 0) return -1;
    if (xy_net_has_ctl_or_nul(ca_path.ptr, ca_path.len, true)) return -1;
    pthread_mutex_lock(&s->mu);
    if (s->started) {
        pthread_mutex_unlock(&s->mu);
        return -1;
    }
    char *copy = (char *)malloc((size_t)ca_path.len + 1);
    if (!copy) {
        pthread_mutex_unlock(&s->mu);
        return -2;
    }
    memcpy(copy, ca_path.ptr, (size_t)ca_path.len);
    copy[ca_path.len] = '\0';
    free(s->ca_bundle);
    s->ca_bundle = copy;
    (void)curl_easy_setopt(s->easy, CURLOPT_CAINFO, s->ca_bundle);
    pthread_mutex_unlock(&s->mu);
    return 0;
}

int64_t xy_net_stream_start(int64_t handle) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s) return -1;
    pthread_mutex_lock(&s->mu);
    if (s->started) {
        pthread_mutex_unlock(&s->mu);
        return -1;
    }
    if (s->req_headers) {
        (void)curl_easy_setopt(s->easy, CURLOPT_HTTPHEADER, s->req_headers);
    }
    CURLMcode mc = curl_multi_add_handle(s->multi, s->easy);
    if (mc != CURLM_OK) {
        snprintf(s->err_msg, sizeof(s->err_msg), "%s", curl_multi_strerror(mc));
        pthread_mutex_unlock(&s->mu);
        return -(10 + (int64_t)mc);
    }
    s->started = true;
    int still_running = 0;
    (void)curl_multi_perform(s->multi, &still_running);
    pthread_mutex_unlock(&s->mu);
    return 0;
}

static void xy_net_drain_info(XyNetStream *s) {
    int msgs_left = 0;
    CURLMsg *msg = NULL;
    while ((msg = curl_multi_info_read(s->multi, &msgs_left)) != NULL) {
        if (msg->msg == CURLMSG_DONE && msg->easy_handle == s->easy) {
            s->final_code = msg->data.result;
            (void)curl_easy_getinfo(s->easy, CURLINFO_RESPONSE_CODE, &s->status_code);
            s->done = true;
        }
    }
}

/* Returns:
 *     0 : HTTP response status & headers have arrived (or transfer finished cleanly)
 *    -1 : poll slice elapsed with headers not yet complete (check CancelToken/deadline and retry)
 *    -2 : invalid or unstarted handle
 *  <= -10 : libcurl transport error (`-(10 + CURLcode)`).
 */
int64_t xy_net_stream_wait_headers(int64_t handle, int64_t wait_ms) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s) return -2;

    pthread_mutex_lock(&s->mu);
    if (!s->started) {
        pthread_mutex_unlock(&s->mu);
        return -2;
    }
    int64_t slice_ms = (wait_ms < 0) ? 50 : wait_ms;
    int64_t deadline = xy_net_now_ms() + slice_ms;

    while (!s->headers_done && !s->done) {
        int still_running = 0;
        CURLMcode mc = curl_multi_perform(s->multi, &still_running);
        if (mc != CURLM_OK) {
            snprintf(s->err_msg, sizeof(s->err_msg), "%s", curl_multi_strerror(mc));
            s->done = true;
            s->final_code = CURLE_RECV_ERROR;
            break;
        }
        xy_net_drain_info(s);
        if (s->headers_done || s->done) {
            break;
        }
        int64_t rem = deadline - xy_net_now_ms();
        if (rem <= 0) {
            pthread_mutex_unlock(&s->mu);
            return -1;
        }
        int poll_ms = (rem > 50) ? 50 : (int)rem;
        int numfds = 0;
        mc = curl_multi_poll(s->multi, NULL, 0, poll_ms, &numfds);
        if (mc != CURLM_OK) {
            snprintf(s->err_msg, sizeof(s->err_msg), "%s", curl_multi_strerror(mc));
            s->done = true;
            s->final_code = CURLE_RECV_ERROR;
            break;
        }
    }

    if (s->status_code == 0) {
        (void)curl_easy_getinfo(s->easy, CURLINFO_RESPONSE_CODE, &s->status_code);
    }
    if (s->done && s->final_code != CURLE_OK) {
        CURLcode fc = s->final_code;
        pthread_mutex_unlock(&s->mu);
        return -(10 + (int64_t)fc);
    }
    if (s->headers_done || s->done) {
        pthread_mutex_unlock(&s->mu);
        return 0;
    }
    pthread_mutex_unlock(&s->mu);
    return -1;
}

/* Returns:
 *   > 0 : exact byte count written into `out_buf`
 *     0 : clean EOF (transfer completed with CURLE_OK)
 *    -1 : poll slice elapsed with no bytes yet (caller should check CancelToken/deadline and retry)
 *  <= -10 : libcurl transport error (`-(10 + CURLcode)`).
 */
int64_t xy_net_stream_read_chunk(int64_t handle, int64_t wait_ms, XyMutByteView out_buf) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s || out_buf.len <= 0) return -2;

    pthread_mutex_lock(&s->mu);
    if (!s->started) {
        pthread_mutex_unlock(&s->mu);
        return -2;
    }
    int64_t slice_ms = (wait_ms < 0) ? 50 : wait_ms;
    int64_t deadline = xy_net_now_ms() + slice_ms;

    while (s->len == 0 && !s->done) {
        int still_running = 0;
        CURLMcode mc = curl_multi_perform(s->multi, &still_running);
        if (mc != CURLM_OK) {
            snprintf(s->err_msg, sizeof(s->err_msg), "%s", curl_multi_strerror(mc));
            s->done = true;
            s->final_code = CURLE_RECV_ERROR;
            break;
        }
        xy_net_drain_info(s);
        if (s->len > 0 || s->done) {
            break;
        }
        int64_t rem = deadline - xy_net_now_ms();
        if (rem <= 0) {
            pthread_mutex_unlock(&s->mu);
            return -1;
        }
        int poll_ms = (rem > 50) ? 50 : (int)rem;
        int numfds = 0;
        mc = curl_multi_poll(s->multi, NULL, 0, poll_ms, &numfds);
        if (mc != CURLM_OK) {
            snprintf(s->err_msg, sizeof(s->err_msg), "%s", curl_multi_strerror(mc));
            s->done = true;
            s->final_code = CURLE_RECV_ERROR;
            break;
        }
    }

    if (s->len > 0) {
        size_t take = s->len;
        if (take > (size_t)out_buf.len) {
            take = (size_t)out_buf.len;
        }
        memcpy(out_buf.ptr, s->buf + s->head, take);
        s->head += take;
        s->len -= take;
        if (s->len == 0) {
            s->head = 0;
        }
        if (s->status_code == 0) {
            (void)curl_easy_getinfo(s->easy, CURLINFO_RESPONSE_CODE, &s->status_code);
        }
        pthread_mutex_unlock(&s->mu);
        return (int64_t)take;
    }

    if (s->done) {
        if (s->status_code == 0) {
            (void)curl_easy_getinfo(s->easy, CURLINFO_RESPONSE_CODE, &s->status_code);
        }
        CURLcode fc = s->final_code;
        if (s->oom && fc == CURLE_OK) {
            fc = CURLE_OUT_OF_MEMORY;
        }
        pthread_mutex_unlock(&s->mu);
        if (fc != CURLE_OK) {
            return -(10 + (int64_t)fc);
        }
        return 0;
    }

    pthread_mutex_unlock(&s->mu);
    return -1;
}

int64_t xy_net_stream_status(int64_t handle) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s) return 0;
    pthread_mutex_lock(&s->mu);
    if (s->status_code == 0 && s->started) {
        (void)curl_easy_getinfo(s->easy, CURLINFO_RESPONSE_CODE, &s->status_code);
    }
    int64_t st = (int64_t)s->status_code;
    pthread_mutex_unlock(&s->mu);
    return st;
}

int64_t xy_net_stream_headers(int64_t handle, XyMutByteView out_buf) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s || out_buf.len <= 0) return 0;
    pthread_mutex_lock(&s->mu);
    size_t take = s->hdr_len;
    if (take > (size_t)out_buf.len) {
        take = (size_t)out_buf.len;
    }
    if (take > 0) {
        memcpy(out_buf.ptr, s->hdr_buf, take);
    }
    pthread_mutex_unlock(&s->mu);
    return (int64_t)take;
}

int64_t xy_net_stream_error_msg(int64_t handle, XyMutByteView out_buf) {
    XyNetStream *s = xy_net_get_stream(handle);
    if (!s || out_buf.len <= 0) return 0;
    pthread_mutex_lock(&s->mu);
    const char *msg = s->err_msg[0] != '\0' ? s->err_msg : curl_easy_strerror(s->final_code);
    size_t len = msg ? strlen(msg) : 0;
    if (len > (size_t)out_buf.len) {
        len = (size_t)out_buf.len;
    }
    if (len > 0) {
        memcpy(out_buf.ptr, msg, len);
    }
    pthread_mutex_unlock(&s->mu);
    return (int64_t)len;
}

void xy_net_stream_close(int64_t handle) {
    if (handle <= 0 || handle > XY_NET_MAX_STREAMS) {
        return;
    }
    pthread_mutex_lock(&g_xy_net_table_mu);
    XyNetStream *s = g_xy_net_slots[handle - 1];
    g_xy_net_slots[handle - 1] = NULL;
    pthread_mutex_unlock(&g_xy_net_table_mu);
    if (s) {
        xy_net_destroy_stream(s);
    }
}
