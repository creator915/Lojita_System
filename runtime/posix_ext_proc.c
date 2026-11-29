#define _GNU_SOURCE
#include "posix_host.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

#ifndef P_PIDFD
#define P_PIDFD 3
#endif

extern char **environ;
lean_obj_res lojita_posix_net_call(uint32_t code, uint64_t a,
    uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y);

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

lean_obj_res lojita_posix_proc_net_call(uint32_t code, uint64_t a,
        uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y) {
    size_t nx = lean_sarray_size(x), ny = lean_sarray_size(y);
    int fd = (int)a;
    switch (code) {
    case 55: return preply(0, 0, pbuf_copy(lojita_saved_argv0, strlen(lojita_saved_argv0)));
    case 56: return do_get_environ();
    case 57: return do_sysinfo();
    case 58: return do_spawn(a, (int)b, lean_sarray_cptr(x), nx, lean_sarray_cptr(y), ny);
    case 59: case 80: {
        siginfo_t inf; memset(&inf, 0, sizeof inf);
        struct rusage ru; memset(&ru, 0, sizeof ru);
        if (syscall(SYS_waitid, P_PIDFD, fd, &inf, WEXITED | (b ? WNOHANG : 0), &ru) < 0) return pstatus(-1);
        if (inf.si_pid == 0) return preply(0, 0, NULL);
        uint64_t st = (inf.si_code == CLD_EXITED)
            ? (1ULL | ((uint64_t)(inf.si_status & 0xff) << 8))
            : (2ULL | ((uint64_t)inf.si_status << 8));
        if (code == 59) return preply(0, st, NULL);
        uint64_t stats[3] = {
            (uint64_t)ru.ru_utime.tv_sec * 1000000000ULL + (uint64_t)ru.ru_utime.tv_usec * 1000ULL,
            (uint64_t)ru.ru_stime.tv_sec * 1000000000ULL + (uint64_t)ru.ru_stime.tv_usec * 1000ULL,
            ru.ru_maxrss > 0 ? (uint64_t)ru.ru_maxrss : 0ULL
        };
        return preply(0, st, pbuf_copy(stats, sizeof stats));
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
    default: return lojita_posix_net_call(code, a, b, c, x, y);
    }
}
