#define _GNU_SOURCE
#include "posix_host.h"
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stddef.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

static lean_object *nbuf_alloc(size_t n) { return lean_alloc_sarray(1, n, n); }
static lean_object *nbuf_copy(const void *src, size_t n) {
    lean_object *out = nbuf_alloc(n);
    if (n) memcpy(lean_sarray_cptr(out), src, n);
    return out;
}
static lean_object *nreply(int error, uint64_t value, lean_object *data) {
    lean_object *out = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(out, 0, lean_unsigned_to_nat((size_t)error));
    lean_ctor_set(out, 1, lean_uint64_to_nat(value));
    lean_ctor_set(out, 2, data ? data : nbuf_alloc(0));
    return lean_io_result_mk_ok(out);
}
static lean_object *nstatus(int64_t rc) {
    return rc < 0 ? nreply(errno, 0, NULL) : nreply(0, (uint64_t)rc, NULL);
}

static int build_sockaddr(uint64_t kind, uint64_t port, const uint8_t *raw, size_t nraw,
        struct sockaddr_storage *ss, socklen_t *slen) {
    memset(ss, 0, sizeof *ss);
    if (kind == 0) {
        if (port > 65535 || nraw < 4) { errno = EINVAL; return -1; }
        struct sockaddr_in *in = (struct sockaddr_in *)ss;
        in->sin_family = AF_INET;
        in->sin_port = htons((uint16_t)port);
        memcpy(&in->sin_addr.s_addr, raw, 4);
        *slen = sizeof *in;
        return 0;
    }
    if (kind == 2) {
        if (port > 65535 || nraw < 16) { errno = EINVAL; return -1; }
        struct sockaddr_in6 *in6 = (struct sockaddr_in6 *)ss;
        in6->sin6_family = AF_INET6;
        in6->sin6_port = htons((uint16_t)port);
        memcpy(&in6->sin6_addr, raw, 16);
        *slen = sizeof *in6;
        return 0;
    }
    const char *p = (const char *)raw;
    size_t n = nraw ? strnlen(p, nraw) : 0;
    struct sockaddr_un *un = (struct sockaddr_un *)ss;
    if (n == 0 || n >= sizeof un->sun_path) { errno = EINVAL; return -1; }
    un->sun_family = AF_UNIX;
    memcpy(un->sun_path, p, n + 1);
    *slen = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + n + 1);
    return 0;
}

static size_t encode_sockaddr(const struct sockaddr_storage *ss, socklen_t slen, uint8_t *dst) {
    if (slen < 2) return 0;
    if (ss->ss_family == AF_INET && slen >= (socklen_t)sizeof(struct sockaddr_in)) {
        const struct sockaddr_in *in = (const struct sockaddr_in *)ss;
        uint16_t port = ntohs(in->sin_port);
        dst[0] = 1;
        memcpy(dst + 1, &port, 2);
        memcpy(dst + 3, &in->sin_addr.s_addr, 4);
        return 7;
    }
    if (ss->ss_family == AF_INET6 && slen >= (socklen_t)sizeof(struct sockaddr_in6)) {
        const struct sockaddr_in6 *in6 = (const struct sockaddr_in6 *)ss;
        uint16_t port = ntohs(in6->sin6_port);
        dst[0] = 2;
        memcpy(dst + 1, &port, 2);
        memcpy(dst + 3, &in6->sin6_addr, 16);
        return 19;
    }
    if (ss->ss_family == AF_UNIX) {
        const struct sockaddr_un *un = (const struct sockaddr_un *)ss;
        size_t ulen = slen > offsetof(struct sockaddr_un, sun_path) ? slen - offsetof(struct sockaddr_un, sun_path) : 0;
        if (ulen && un->sun_path[ulen - 1] == 0) ulen--;
        if (ulen > 108) ulen = 108;
        uint16_t u16 = (uint16_t)ulen;
        dst[0] = 3;
        memcpy(dst + 1, &u16, 2);
        if (ulen) memcpy(dst + 3, un->sun_path, ulen);
        return 3 + ulen;
    }
    return 0;
}

lean_obj_res lojita_posix_net_call(uint32_t code, uint64_t a,
        uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y) {
    const uint8_t *xb = lean_sarray_cptr(x), *yb = lean_sarray_cptr(y);
    size_t nx = lean_sarray_size(x), ny = lean_sarray_size(y);
    int fd = (int)a, pair[2];
    struct sockaddr_storage ss;
    socklen_t slen = sizeof ss;
    switch (code) {
    case 61: {
        int dom = a ? AF_UNIX : AF_INET;
        int ty = (b ? SOCK_DGRAM : SOCK_STREAM) | ((c & 1) ? SOCK_NONBLOCK : 0) | ((c & 2) ? SOCK_CLOEXEC : 0);
        return nstatus(socket(dom, ty, 0));
    }
    case 62: {
        int ty = (a ? SOCK_DGRAM : SOCK_STREAM) | (b ? SOCK_NONBLOCK : 0) | (c ? SOCK_CLOEXEC : 0);
        if (socketpair(AF_UNIX, ty, 0, pair) < 0) return nstatus(-1);
        return nreply(0, (uint64_t)pair[0], nbuf_copy(&pair[1], sizeof(int)));
    }
    case 63:
        if (build_sockaddr(b, c, xb, nx, &ss, &slen) < 0) return nstatus(-1);
        return nstatus(bind(fd, (struct sockaddr *)&ss, slen));
    case 64: return nstatus(listen(fd, (int)b));
    case 65: return nstatus(accept4(fd, NULL, NULL, (b ? SOCK_NONBLOCK : 0) | (c ? SOCK_CLOEXEC : 0)));
    case 66:
        if (build_sockaddr(b, c, xb, nx, &ss, &slen) < 0) return nstatus(-1);
        return nstatus(connect(fd, (struct sockaddr *)&ss, slen));
    case 67: {
        int rc = b ? getpeername(fd, (struct sockaddr *)&ss, &slen) : getsockname(fd, (struct sockaddr *)&ss, &slen);
        if (rc < 0) return nstatus(-1);
        uint8_t abuf[128];
        size_t alen = encode_sockaddr(&ss, slen, abuf);
        if (!alen) return nreply(EAFNOSUPPORT, 0, NULL);
        return nreply(0, 0, nbuf_copy(abuf, alen));
    }
    case 68: {
        int val = c ? 1 : 0;
        int lvl = (b == 1) ? IPPROTO_TCP : SOL_SOCKET;
        int opt = (b == 1) ? TCP_NODELAY : (b == 3 ? SO_KEEPALIVE : SO_REUSEADDR);
        return nstatus(setsockopt(fd, lvl, opt, &val, sizeof val));
    }
    case 69: {
        if (!b) return nstatus(send(fd, xb, nx, MSG_NOSIGNAL));
        if (build_sockaddr(b - 1, c, yb, ny, &ss, &slen) < 0) return nstatus(-1);
        return nstatus(sendto(fd, xb, nx, MSG_NOSIGNAL, (struct sockaddr *)&ss, slen));
    }
    case 70: {
        size_t n = b > 0x7fff0000 ? 0x7fff0000 : (size_t)b;
        lean_object *out = nbuf_alloc(n + 128);
        memset(&ss, 0, sizeof ss);
        slen = sizeof ss;
        ssize_t k = recvfrom(fd, lean_sarray_cptr(out), n, 0, (struct sockaddr *)&ss, &slen);
        if (k < 0) { int e = errno; lean_dec(out); return nreply(e, 0, NULL); }
        size_t alen = encode_sockaddr(&ss, slen, lean_sarray_cptr(out) + (size_t)k);
        lean_sarray_set_size(out, (size_t)k + alen);
        return nreply(0, (uint64_t)k, out);
    }
    case 73: {
        size_t nfds = ny / sizeof(int);
        if (nfds > 8) return nreply(EINVAL, 0, NULL);
        struct iovec iov = { (void *)xb, nx };
        char cbuf[CMSG_SPACE(8 * sizeof(int))];
        memset(cbuf, 0, sizeof cbuf);
        struct msghdr msg; memset(&msg, 0, sizeof msg);
        msg.msg_iov = &iov; msg.msg_iovlen = 1;
        if (nfds > 0) {
            msg.msg_control = cbuf; msg.msg_controllen = CMSG_SPACE(nfds * sizeof(int));
            struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
            cm->cmsg_level = SOL_SOCKET; cm->cmsg_type = SCM_RIGHTS; cm->cmsg_len = CMSG_LEN(nfds * sizeof(int));
            memcpy(CMSG_DATA(cm), yb, nfds * sizeof(int));
        }
        ssize_t sr;
        do { sr = sendmsg(fd, &msg, MSG_NOSIGNAL); } while (sr < 0 && errno == EINTR);
        return nstatus(sr);
    }
    case 78: {
        int dom = (a == 2) ? AF_UNIX : ((a == 1) ? AF_INET6 : AF_INET);
        int base = (b == 0) ? SOCK_STREAM : ((b == 2) ? SOCK_RAW : SOCK_DGRAM);
        int proto = (b == 2 || b == 3) ? (dom == AF_INET6 ? IPPROTO_ICMPV6 : IPPROTO_ICMP) : 0;
        int fl = ((c & 1) ? SOCK_NONBLOCK : 0) | ((c & 2) ? SOCK_CLOEXEC : 0);
        return nstatus(socket(dom, base | fl, proto));
    }
    case 79: {
        int err = 0; socklen_t elen = sizeof err;
        if (getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &elen) < 0) return nstatus(-1);
        return nreply(0, (uint64_t)(err > 0 ? err : 0), NULL);
    }
    default: return nreply(ENOSYS, 0, NULL);
    }
}
