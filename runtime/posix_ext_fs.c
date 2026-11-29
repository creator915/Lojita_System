#define _GNU_SOURCE
#include "posix_host.h"
#include <errno.h>
#include <fcntl.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/inotify.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/xattr.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

lean_obj_res lojita_posix_proc_net_call(uint32_t code, uint64_t a,
    uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y);

static lean_object *buf_alloc(size_t n) { return lean_alloc_sarray(1, n, n); }
static lean_object *buf_copy(const void *src, size_t n) {
    lean_object *out = buf_alloc(n);
    if (n) memcpy(lean_sarray_cptr(out), src, n);
    return out;
}
static lean_object *mk_reply(int error, uint64_t value, lean_object *data) {
    lean_object *out = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(out, 0, lean_unsigned_to_nat((size_t)error));
    lean_ctor_set(out, 1, lean_uint64_to_nat(value));
    lean_ctor_set(out, 2, data ? data : buf_alloc(0));
    return lean_io_result_mk_ok(out);
}
static lean_object *mk_status(int64_t rc) {
    return rc < 0 ? mk_reply(errno, 0, NULL) : mk_reply(0, (uint64_t)rc, NULL);
}

struct lojita_dirent64 {
    uint64_t d_ino;
    int64_t d_off;
    unsigned short d_reclen;
    unsigned char d_type;
    char d_name[];
};

static uint8_t mode_to_dtype(mode_t m) {
    switch (m & S_IFMT) {
    case S_IFREG: return 8;
    case S_IFDIR: return 4;
    case S_IFLNK: return 10;
    case S_IFIFO: return 1;
    case S_IFCHR: return 2;
    case S_IFBLK: return 6;
    case S_IFSOCK: return 12;
    default: return 8;
    }
}

static lean_object *do_getdents64(int fd, uint64_t max_entries) {
    if (max_entries == 0) return mk_reply(0, 0, NULL);
    char kbuf[32768];
    ssize_t nread = syscall(SYS_getdents64, fd, kbuf, sizeof kbuf);
    if (nread < 0) return mk_status(-1);
    if (nread == 0) return mk_reply(0, 0, NULL);
    uint8_t *out_raw = malloc((size_t)nread * 2 + 64);
    if (!out_raw) return mk_reply(ENOMEM, 0, NULL);
    size_t pos = 0, out_len = 0;
    uint64_t count = 0;
    int64_t resume_off = -1;
    while (pos < (size_t)nread) {
        struct lojita_dirent64 *d = (struct lojita_dirent64 *)(kbuf + pos);
        if (count >= max_entries) break;
        uint8_t dt = d->d_type;
        if (dt == 0) {
            struct stat st;
            if (fstatat(fd, d->d_name, &st, AT_SYMLINK_NOFOLLOW) == 0)
                dt = mode_to_dtype(st.st_mode);
            else dt = 8;
        }
        uint16_t nlen = (uint16_t)strlen(d->d_name);
        memcpy(out_raw + out_len, &d->d_ino, 8); out_len += 8;
        out_raw[out_len++] = dt;
        memcpy(out_raw + out_len, &nlen, 2); out_len += 2;
        memcpy(out_raw + out_len, d->d_name, nlen); out_len += nlen;
        resume_off = d->d_off;
        count++;
        pos += d->d_reclen;
    }
    if (pos < (size_t)nread && resume_off >= 0) (void)lseek(fd, (off_t)resume_off, SEEK_SET);
    lean_object *data = buf_copy(out_raw, out_len);
    free(out_raw);
    return mk_reply(0, count, data);
}

static lean_object *pack_statfs(const struct statfs *s) {
    uint64_t v[6] = {(uint64_t)s->f_bsize, (uint64_t)s->f_blocks, (uint64_t)s->f_bfree,
                     (uint64_t)s->f_bavail, (uint64_t)s->f_files, (uint64_t)s->f_ffree};
    return mk_reply(0, 0, buf_copy(v, sizeof v));
}

static void decode_ts(uint64_t tag, uint64_t ns, struct timespec *ts) {
    if (tag == 0) { ts->tv_sec = 0; ts->tv_nsec = UTIME_OMIT; }
    else if (tag == 1) { ts->tv_sec = 0; ts->tv_nsec = UTIME_NOW; }
    else { ts->tv_sec = (time_t)(ns / 1000000000ULL); ts->tv_nsec = (long)(ns % 1000000000ULL); }
}

lean_obj_res lojita_posix_ext_call(uint32_t code, uint64_t a,
        uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y) {
    const char *p = (const char *)lean_sarray_cptr(x);
    const char *q = (const char *)lean_sarray_cptr(y);
    size_t nx = lean_sarray_size(x);
    int fd = (int)a;
    struct statfs sfs;
    struct timespec ts;
    switch (code) {
    case 34: return mk_status(fcntl(fd, c ? F_DUPFD_CLOEXEC : F_DUPFD, (int)b));
    case 35: return mk_status(syscall(SYS_close_range, (unsigned int)a, (unsigned int)b, 0U));
    case 36: return do_getdents64(fd, b);
    case 37: return mk_status(fchmod(fd, (mode_t)b));
    case 38: return mk_status(fchmodat(fd, p, (mode_t)b, 0));
    case 39: return mk_reply(0, (uint64_t)umask((mode_t)a), NULL);
    case 40: return mk_status(faccessat(fd, p, (int)b, c ? AT_EACCESS : 0));
    case 41: return mk_status(ftruncate(fd, (off_t)b));
    case 42: return mk_status(b ? fdatasync(fd) : fsync(fd));
    case 43: {
        if (nx < 32) return mk_reply(EINVAL, 0, NULL);
        uint64_t raw[4];
        memcpy(raw, p, 32);
        struct timespec pair_ts[2];
        decode_ts(raw[0], raw[1], &pair_ts[0]);
        decode_ts(raw[2], raw[3], &pair_ts[1]);
        return mk_status((b & 1) ? utimensat(fd, q, pair_ts, (b & 2) ? 0 : AT_SYMLINK_NOFOLLOW)
                                 : futimens(fd, pair_ts));
    }
    case 44: return mk_status(fchdir(fd));
    case 45: return mk_status(syscall(SYS_renameat2, fd, p, (int)b, q, (unsigned int)c));
    case 46: {
        int op = ((b & 2) ? LOCK_UN : ((b & 1) ? LOCK_EX : LOCK_SH)) | ((b & 4) ? LOCK_NB : 0);
        return mk_status(flock(fd, op));
    }
    case 47: return mk_status(linkat(fd, p, (int)b, q, c ? AT_SYMLINK_FOLLOW : 0));
    case 48: if (statfs(p, &sfs) < 0) return mk_status(-1); return pack_statfs(&sfs);
    case 49: if (fstatfs(fd, &sfs) < 0) return mk_status(-1); return pack_statfs(&sfs);
    case 50: return mk_status(inotify_init1((a ? IN_NONBLOCK : 0) | (b ? IN_CLOEXEC : 0)));
    case 51: return mk_status(inotify_add_watch(fd, p, (uint32_t)b));
    case 52: return mk_status(inotify_rm_watch(fd, (int)b));
    case 53: {
        int fl = O_RDWR | O_NOCTTY | (a ? O_NONBLOCK : 0) | (b ? O_CLOEXEC : 0);
        int mfd = posix_openpt(fl);
        if (mfd < 0) return mk_status(-1);
        char sname[128];
        if (grantpt(mfd) < 0 || unlockpt(mfd) < 0 || ptsname_r(mfd, sname, sizeof sname) != 0) {
            int e = errno; close(mfd); return mk_reply(e, 0, NULL);
        }
        int sfd = open(sname, fl);
        if (sfd < 0) { int e = errno; close(mfd); return mk_reply(e, 0, NULL); }
        return mk_reply(0, (uint64_t)mfd, buf_copy(&sfd, sizeof sfd));
    }
    case 54: {
        int qsel = (b && c) ? TCIOFLUSH : (b ? TCIFLUSH : TCOFLUSH);
        return mk_status(tcflush(fd, qsel));
    }
    case 71:
        if (clock_gettime(CLOCK_REALTIME, &ts)) return mk_status(-1);
        return mk_reply(0, (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec, NULL);
    case 72: {
        size_t n = a > 65536 ? 65536 : (size_t)a;
        lean_object *out = buf_alloc(n);
        size_t off = 0;
        while (off < n) {
            ssize_t r = syscall(SYS_getrandom, lean_sarray_cptr(out) + off, n - off, 0);
            if (r < 0) {
                if (errno == EINTR) continue;
                int e = errno; lean_dec(out); return mk_reply(e, 0, NULL);
            }
            off += (size_t)r;
        }
        return mk_reply(0, n, out);
    }
    case 74: return mk_status(mkfifoat(fd, p, (mode_t)b));
    case 75: {
        ssize_t sz = a ? fgetxattr((int)(a - 1), q, NULL, 0) : (b ? getxattr(p, q, NULL, 0) : lgetxattr(p, q, NULL, 0));
        if (sz <= 0) return sz < 0 ? mk_status(-1) : mk_reply(0, 0, NULL);
        lean_object *out = buf_alloc((size_t)sz);
        void *dst = lean_sarray_cptr(out);
        ssize_t r = a ? fgetxattr((int)(a - 1), q, dst, (size_t)sz) : (b ? getxattr(p, q, dst, (size_t)sz) : lgetxattr(p, q, dst, (size_t)sz));
        if (r < 0) { int e = errno; lean_dec(out); return mk_reply(e, 0, NULL); }
        lean_sarray_set_size(out, (size_t)r);
        return mk_reply(0, (uint64_t)r, out);
    }
    case 76: {
        const char *nm = p + strlen(p) + 1;
        size_t ny = lean_sarray_size(y);
        if (b == 0xffff)
            return mk_status(a ? fremovexattr((int)(a - 1), nm) : (c ? removexattr(p, nm) : lremovexattr(p, nm)));
        return mk_status(a ? fsetxattr((int)(a - 1), nm, q, ny, (int)b)
                           : (c ? setxattr(p, nm, q, ny, (int)b) : lsetxattr(p, nm, q, ny, (int)b)));
    }
    case 77: {
        ssize_t sz = a ? flistxattr((int)(a - 1), NULL, 0) : (b ? listxattr(p, NULL, 0) : llistxattr(p, NULL, 0));
        if (sz <= 0) return sz < 0 ? mk_status(-1) : mk_reply(0, 0, NULL);
        lean_object *out = buf_alloc((size_t)sz);
        char *dst = (char *)lean_sarray_cptr(out);
        ssize_t r = a ? flistxattr((int)(a - 1), dst, (size_t)sz) : (b ? listxattr(p, dst, (size_t)sz) : llistxattr(p, dst, (size_t)sz));
        if (r < 0) { int e = errno; lean_dec(out); return mk_reply(e, 0, NULL); }
        lean_sarray_set_size(out, (size_t)r);
        return mk_reply(0, (uint64_t)r, out);
    }
    default: return lojita_posix_proc_net_call(code, a, b, c, x, y);
    }
}
