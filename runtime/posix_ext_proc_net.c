#define _GNU_SOURCE
#include "posix_host.h"
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/resource.h>
#include <sys/socket.h>
#include <sys/syscall.h>
#include <sys/un.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef P_PIDFD
#define P_PIDFD 3
#endif

extern char **environ;

static lean_object *pbuf_alloc(size_t n) { return lean_alloc_sarray(1, n, n); }
static lean_object *pbuf_copy(const void *src, size_t n) {
    lean_object *out = pbuf_alloc(n);
    if (n) memcpy(lean_sarray_cptr(out), src, n);
    return out;
}
static lean_object *preply(int error, uint64_t value, lean_object *data) {
    lean_object *out = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(out, 0, lean_unsigned_to_nat((size_t)error));
    lean_ctor_set(out, 1, lean_uint64_to_nat(value));
    lean_ctor_set(out, 2, data ? data : pbuf_alloc(0));
    return lean_io_result_mk_ok(out);
}
static lean_object *pstatus(int64_t rc) {
    return rc < 0 ? preply(errno, 0, NULL) : preply(0, (uint64_t)rc, NULL);
}

static lean_object *do_get_environ(void) {
    size_t cap = 4096, len = 0, cnt = 0;
    uint8_t *buf = malloc(cap);
    if (!buf) return preply(ENOMEM, 0, NULL);
    for (char **e = environ; e && *e; ++e) {
        const char *eq = strchr(*e, '=');
        if (!eq) continue;
        uint32_t kl = (uint32_t)(eq - *e), vl = (uint32_t)strlen(eq + 1);
        while (len + 8 + kl + vl > cap) {
            cap *= 2;
            uint8_t *nb = realloc(buf, cap);
            if (!nb) { free(buf); return preply(ENOMEM, 0, NULL); }
            buf = nb;
        }
        memcpy(buf + len, &kl, 4); len += 4;
        memcpy(buf + len, &vl, 4); len += 4;
        memcpy(buf + len, *e, kl); len += kl;
        memcpy(buf + len, eq + 1, vl); len += vl;
        cnt++;
    }
    lean_object *out = pbuf_copy(buf, len);
    free(buf);
    return preply(0, cnt, out);
}

static lean_object *do_sysinfo(void) {
    struct rlimit rl = {1024, 1048576}; (void)getrlimit(RLIMIT_NOFILE, &rl);
    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    struct utsname uts; memset(&uts, 0, sizeof uts); (void)uname(&uts);
    uint64_t nums[9] = { (uint64_t)getpid(), (uint64_t)getppid(), (uint64_t)getuid(), (uint64_t)geteuid(),
        (uint64_t)getgid(), (uint64_t)getegid(), (uint64_t)rl.rlim_cur, (uint64_t)rl.rlim_max, ncpu > 0 ? (uint64_t)ncpu : 1 };
    uint16_t l1 = (uint16_t)strlen(uts.sysname), l2 = (uint16_t)strlen(uts.release), l3 = (uint16_t)strlen(uts.machine);
    lean_object *out = pbuf_alloc(sizeof nums + 6 + l1 + l2 + l3);
    uint8_t *dst = lean_sarray_cptr(out); size_t off = sizeof nums;
    memcpy(dst, nums, sizeof nums);
    memcpy(dst + off, &l1, 2); off += 2; memcpy(dst + off, uts.sysname, l1); off += l1;
    memcpy(dst + off, &l2, 2); off += 2; memcpy(dst + off, uts.release, l2); off += l2;
    memcpy(dst + off, &l3, 2); off += 2; memcpy(dst + off, uts.machine, l3);
    return preply(0, 0, out);
}

static lean_object *do_spawn(uint64_t flags, int pty_fd, const uint8_t *x, size_t nx, const uint8_t *y, size_t ny) {
    if (nx < 8 || ny % 8 != 0) return preply(EINVAL, 0, NULL);
    size_t pos = 0;
    const char *prog = (const char *)(x + pos); pos += strlen(prog) + 1;
    const char *cwd = (const char *)(x + pos); pos += strlen(cwd) + 1;
    if (pos + 8 > nx) return preply(EINVAL, 0, NULL);
    uint32_t argc = 0, envc = 0;
    memcpy(&argc, x + pos, 4); pos += 4;
    char **argv = calloc((size_t)argc + 1, sizeof(char *));
    if (!argv) return preply(ENOMEM, 0, NULL);
    for (uint32_t i = 0; i < argc; ++i) { argv[i] = (char *)(x + pos); pos += strlen(argv[i]) + 1; }
    memcpy(&envc, x + pos, 4); pos += 4;
    char **envp = NULL;
    if (flags & 4) {
        envp = calloc((size_t)envc + 1, sizeof(char *));
        if (!envp) { free(argv); return preply(ENOMEM, 0, NULL); }
        for (uint32_t i = 0; i < envc; ++i) { envp[i] = (char *)(x + pos); pos += strlen(envp[i]) + 1; }
    }
    int ep[2];
    if (pipe2(ep, O_CLOEXEC) < 0) { free(argv); free(envp); return pstatus(-1); }
    size_t nfds = ny / 8;
    pid_t pid = fork();
    if (pid < 0) {
        int e = errno; close(ep[0]); close(ep[1]); free(argv); free(envp);
        return preply(e, 0, NULL);
    }
    if (pid == 0) {
        close(ep[0]);
        struct sigaction dfl = {.sa_handler = SIG_DFL};
        sigemptyset(&dfl.sa_mask);
        (void)sigaction(SIGINT, &dfl, NULL);
        (void)sigaction(SIGPIPE, &dfl, NULL);
        (void)sigaction(SIGWINCH, &dfl, NULL);
        sigset_t empty; sigemptyset(&empty);
        (void)sigprocmask(SIG_SETMASK, &empty, NULL);
        int max_fd = ep[1];
        for (size_t i = 0; i < nfds; ++i) {
            uint32_t sfd, dfd;
            memcpy(&sfd, y + 8 * i, 4); memcpy(&dfd, y + 8 * i + 4, 4);
            if ((int)sfd > max_fd) max_fd = (int)sfd;
            if ((int)dfd > max_fd) max_fd = (int)dfd;
        }
        if ((flags & 2) && pty_fd > max_fd) max_fd = pty_fd;
        int base = max_fd + 16;
        if (dup2(ep[1], base) < 0) goto child_fail;
        (void)fcntl(base, F_SETFD, FD_CLOEXEC);
        int staged_pty = -1;
        if (flags & 2) {
            staged_pty = base + 1;
            if (dup2(pty_fd, staged_pty) < 0) { ep[1] = base; goto child_fail; }
            (void)fcntl(staged_pty, F_SETFD, FD_CLOEXEC);
        }
        for (size_t i = 0; i < nfds; ++i) {
            uint32_t sfd; memcpy(&sfd, y + 8 * i, 4);
            if (dup2((int)sfd, base + 2 + (int)i) < 0) { ep[1] = base; goto child_fail; }
        }
        if (flags & 2) {
            if (setsid() < 0 || ioctl(staged_pty, TIOCSCTTY, 0) < 0) { ep[1] = base; goto child_fail; }
        } else if (flags & 1) {
            (void)setpgid(0, 0);
        }
        if ((flags & 8) && chdir(cwd) < 0) { ep[1] = base; goto child_fail; }
        for (size_t i = 0; i < nfds; ++i) {
            uint32_t dfd; memcpy(&dfd, y + 8 * i + 4, 4);
            if (dup2(base + 2 + (int)i, (int)dfd) < 0) { ep[1] = base; goto child_fail; }
            (void)fcntl((int)dfd, F_SETFD, 0);
        }
        for (int fd_i = 0; fd_i < base; ++fd_i) {
            int keep = 0;
            for (size_t j = 0; j < nfds; ++j) {
                uint32_t dfd; memcpy(&dfd, y + 8 * j + 4, 4);
                if (fd_i == (int)dfd) { keep = 1; break; }
            }
            if (!keep) close(fd_i);
        }
        (void)syscall(SYS_close_range, (unsigned int)(base + 2), ~0U, 0U);
        if (flags & 4) execvpe(prog, argv, envp);
        else execvp(prog, argv);
        ep[1] = base;
child_fail:;
        int err = errno;
        if (write(ep[1], &err, sizeof err) < 0) {}
        _exit(127);
    }
    close(ep[1]); free(argv); free(envp);
    int pfd = (int)syscall(SYS_pidfd_open, pid, 0);
    int child_err = 0;
    ssize_t nr = read(ep[0], &child_err, sizeof child_err);
    close(ep[0]);
    if (nr > 0) {
        (void)waitpid(pid, NULL, 0);
        if (pfd >= 0) close(pfd);
        return preply(child_err ? child_err : EIO, 0, NULL);
    }
    if (pfd < 0) return pstatus(-1);
    return preply(0, (uint64_t)pfd, NULL);
}

static int build_sockaddr(uint64_t kind, uint64_t port, const char *p, struct sockaddr_storage *ss, socklen_t *slen) {
    memset(ss, 0, sizeof *ss);
    if (kind == 0) {
        struct sockaddr_in *in = (struct sockaddr_in *)ss;
        in->sin_family = AF_INET;
        in->sin_port = htons((uint16_t)port);
        in->sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        *slen = sizeof *in;
        return 0;
    }
    struct sockaddr_un *un = (struct sockaddr_un *)ss;
    size_t n = strlen(p);
    if (n == 0 || n >= sizeof un->sun_path) { errno = EINVAL; return -1; }
    un->sun_family = AF_UNIX;
    memcpy(un->sun_path, p, n + 1);
    *slen = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + n + 1);
    return 0;
}

lean_obj_res lojita_posix_proc_net_call(uint32_t code, uint64_t a,
        uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y) {
    const char *p = (const char *)lean_sarray_cptr(x);
    size_t nx = lean_sarray_size(x), ny = lean_sarray_size(y);
    int fd = (int)a, pair[2];
    struct sockaddr_storage ss;
    socklen_t slen = sizeof ss;
    switch (code) {
    case 55: return preply(0, 0, pbuf_copy(lojita_saved_argv0, strlen(lojita_saved_argv0)));
    case 56: return do_get_environ();
    case 57: return do_sysinfo();
    case 58: return do_spawn(a, (int)b, lean_sarray_cptr(x), nx, lean_sarray_cptr(y), ny);
    case 59: {
        siginfo_t inf; memset(&inf, 0, sizeof inf);
        if (waitid(P_PIDFD, fd, &inf, WEXITED | (b ? WNOHANG : 0)) < 0) return pstatus(-1);
        if (inf.si_pid == 0) return preply(0, 0, NULL);
        if (inf.si_code == CLD_EXITED) return preply(0, 1ULL | ((uint64_t)(inf.si_status & 0xff) << 8), NULL);
        return preply(0, 2ULL | ((uint64_t)inf.si_status << 8), NULL);
    }
    case 60: {
        if (c) {
            char fpath[64], ibuf[512];
            snprintf(fpath, sizeof fpath, "/proc/self/fdinfo/%d", fd);
            int ifd = open(fpath, O_RDONLY | O_CLOEXEC);
            if (ifd >= 0) {
                ssize_t r = read(ifd, ibuf, sizeof ibuf - 1);
                close(ifd);
                const char *tag = (r > 0 && (ibuf[r] = 0, 1)) ? strstr(ibuf, "Pid:\t") : NULL;
                if (tag) {
                    pid_t kpid = 0;
                    for (const char *s = tag + 5; *s >= '0' && *s <= '9'; ++s) kpid = kpid * 10 + (*s - '0');
                    if (kpid > 1 && kill(-kpid, (int)b) == 0) return preply(0, 0, NULL);
                }
            }
        }
        return pstatus(syscall(SYS_pidfd_send_signal, fd, (int)b, NULL, 0));
    }
    case 61: {
        int dom = a ? AF_UNIX : AF_INET;
        int ty = (b ? SOCK_DGRAM : SOCK_STREAM) | ((c & 1) ? SOCK_NONBLOCK : 0) | ((c & 2) ? SOCK_CLOEXEC : 0);
        return pstatus(socket(dom, ty, 0));
    }
    case 62: {
        int ty = (a ? SOCK_DGRAM : SOCK_STREAM) | (b ? SOCK_NONBLOCK : 0) | (c ? SOCK_CLOEXEC : 0);
        if (socketpair(AF_UNIX, ty, 0, pair) < 0) return pstatus(-1);
        return preply(0, (uint64_t)pair[0], pbuf_copy(&pair[1], sizeof(int)));
    }
    case 63:
        if (build_sockaddr(b, c, p, &ss, &slen) < 0) return pstatus(-1);
        return pstatus(bind(fd, (struct sockaddr *)&ss, slen));
    case 64: return pstatus(listen(fd, (int)b));
    case 65: return pstatus(accept4(fd, NULL, NULL, (b ? SOCK_NONBLOCK : 0) | (c ? SOCK_CLOEXEC : 0)));
    case 66:
        if (build_sockaddr(b, c, p, &ss, &slen) < 0) return pstatus(-1);
        return pstatus(connect(fd, (struct sockaddr *)&ss, slen));
    case 67: {
        int rc = b ? getpeername(fd, (struct sockaddr *)&ss, &slen) : getsockname(fd, (struct sockaddr *)&ss, &slen);
        if (rc < 0) return pstatus(-1);
        if (ss.ss_family == AF_INET) {
            uint16_t port = ntohs(((struct sockaddr_in *)&ss)->sin_port);
            return preply(0, port, NULL);
        }
        if (ss.ss_family == AF_UNIX) {
            const char *up = ((struct sockaddr_un *)&ss)->sun_path;
            size_t ulen = slen > offsetof(struct sockaddr_un, sun_path) ? slen - offsetof(struct sockaddr_un, sun_path) : 0;
            if (ulen && up[ulen - 1] == 0) ulen--;
            return preply(0, 65536ULL, pbuf_copy(up, ulen));
        }
        return preply(EAFNOSUPPORT, 0, NULL);
    }
    case 68: {
        int val = c ? 1 : 0;
        int lvl = (b == 1) ? IPPROTO_TCP : SOL_SOCKET;
        int opt = (b == 1) ? TCP_NODELAY : (b == 3 ? SO_KEEPALIVE : SO_REUSEADDR);
        return pstatus(setsockopt(fd, lvl, opt, &val, sizeof val));
    }
    case 69: {
        if (!b) return pstatus(send(fd, p, nx, MSG_NOSIGNAL));
        const char *ap = (const char *)lean_sarray_cptr(y);
        if (build_sockaddr(b - 1, c, ap, &ss, &slen) < 0) return pstatus(-1);
        return pstatus(sendto(fd, p, nx, MSG_NOSIGNAL, (struct sockaddr *)&ss, slen));
    }
    case 70: {
        size_t n = b > 0x7ffff000 ? 0x7ffff000 : (size_t)b;
        lean_object *out = pbuf_alloc(n);
        ssize_t k = recv(fd, lean_sarray_cptr(out), n, 0);
        if (k < 0) { int e = errno; lean_dec(out); return preply(e, 0, NULL); }
        lean_sarray_set_size(out, (size_t)k);
        return preply(0, (uint64_t)k, out);
    }
    case 73: {
        size_t nfds = ny / sizeof(int);
        if (nfds > 8) return preply(EINVAL, 0, NULL);
        struct iovec iov = { (void *)p, nx };
        char cbuf[CMSG_SPACE(8 * sizeof(int))];
        memset(cbuf, 0, sizeof cbuf);
        struct msghdr msg; memset(&msg, 0, sizeof msg);
        msg.msg_iov = &iov; msg.msg_iovlen = 1;
        if (nfds > 0) {
            msg.msg_control = cbuf; msg.msg_controllen = CMSG_SPACE(nfds * sizeof(int));
            struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
            cm->cmsg_level = SOL_SOCKET; cm->cmsg_type = SCM_RIGHTS; cm->cmsg_len = CMSG_LEN(nfds * sizeof(int));
            memcpy(CMSG_DATA(cm), lean_sarray_cptr(y), nfds * sizeof(int));
        }
        ssize_t sr;
        do { sr = sendmsg(fd, &msg, MSG_NOSIGNAL); } while (sr < 0 && errno == EINTR);
        return pstatus(sr);
    }
    default: return preply(ENOSYS, 0, NULL);
    }
}
