/* Private shim for the session viewer. No HTTP parsing, URL handling,
 * database access, callbacks or worker threads. Use the runtime's clock. */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <netinet/in.h>
#include <poll.h>
#include <stdint.h>
#include <sys/socket.h>
#include <unistd.h>

typedef struct { uint8_t *ptr; int64_t len; } Buffer;
typedef struct { const uint8_t *ptr; int64_t len; } Text;
extern int64_t xylem_time_monotonic_ms(void);

static int setup(int fd) {
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) < 0 || fcntl(fd, F_SETFL, O_NONBLOCK) < 0)
        return -1;
#ifdef SO_NOSIGPIPE
    int yes = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &yes, sizeof yes) < 0) return -1;
#endif
    return 0;
}

/* Use one absolute deadline across every retry, including EINTR. */
static int ready(int fd, short event, int64_t deadline) {
    struct pollfd p = { .fd = fd, .events = event };
    for (;;) {
        int64_t now = xylem_time_monotonic_ms();
        if (now <= 0 || deadline <= now) return 0;
        int64_t left = deadline - now;
        int rc = poll(&p, 1, left < INT_MAX ? (int)left : INT_MAX);
        if (rc >= 0) return rc > 0 && (p.revents & event);
        if (errno != EINTR) return 0;
    }
}

static int retryable(void) {
    return errno == EINTR || errno == EAGAIN || errno == EWOULDBLOCK;
}

int64_t xy_preview_listen(int64_t backlog) {
    if (backlog < 1 || backlog > 8) return -1;
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    struct sockaddr_in addr = { .sin_family = AF_INET, .sin_port = 0,
                                .sin_addr.s_addr = htonl(INADDR_LOOPBACK) };
    if (setup(fd) < 0 || bind(fd, (struct sockaddr *)&addr, sizeof addr) < 0 ||
        listen(fd, (int)backlog) < 0) {
        close(fd);
        return -1;
    }
    return fd;
}

int64_t xy_preview_port(int64_t fd) {
    struct sockaddr_in addr;
    socklen_t len = sizeof addr;
    if (getsockname((int)fd, (struct sockaddr *)&addr, &len) < 0 ||
        addr.sin_family != AF_INET || addr.sin_addr.s_addr != htonl(INADDR_LOOPBACK)) return 0;
    return ntohs(addr.sin_port);
}

int64_t xy_preview_accept(int64_t fd, int64_t deadline) {
    while (ready((int)fd, POLLIN, deadline)) {
        int client = accept((int)fd, NULL, NULL);
        if (client < 0) {
            if (retryable() || errno == ECONNABORTED) continue;
            return -1;
        }
        if (setup(client) == 0) return client;
        close(client);
        return -1;
    }
    return -1;
}

int64_t xy_preview_receive(int64_t fd, int64_t deadline, Buffer dst) {
    while (dst.len > 0 && ready((int)fd, POLLIN, deadline)) {
        ssize_t n = recv((int)fd, dst.ptr, (size_t)dst.len, 0);
        if (n >= 0 || !retryable()) return n;
    }
    return -1;
}

int64_t xy_preview_send(int64_t fd, int64_t deadline, Text src) {
    int flags = 0;
#ifdef MSG_NOSIGNAL
    flags = MSG_NOSIGNAL;
#endif
    while (src.len > 0 && ready((int)fd, POLLOUT, deadline)) {
        ssize_t n = send((int)fd, src.ptr, (size_t)src.len, flags);
        if (n < 0 && retryable()) continue;
        if (n <= 0) return -1;
        src.ptr += n;
        src.len -= n;
    }
    return src.len == 0 ? 0 : -1;
}

void xy_preview_close(int64_t fd) { close((int)fd); }
