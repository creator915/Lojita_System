#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/inotify.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/select.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/sysmacros.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/uio.h>
#include <sys/un.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#ifndef CLOSE_RANGE_UNSHARE
#define CLOSE_RANGE_UNSHARE (1U << 1)
#endif
#ifndef CLOSE_RANGE_CLOEXEC
#define CLOSE_RANGE_CLOEXEC (1U << 2)
#endif
#ifndef FICLONE
#define FICLONE 0x40049409UL
#endif
#ifndef TIOCGPTPEER
#define TIOCGPTPEER 0x5441UL
#endif

#define MAX_FDS 4096
#define MAX_PARKED 64
#define CHUNK_MAX 65536

struct linux_dirent64_raw {
    uint64_t d_ino;
    int64_t d_off;
    unsigned short d_reclen;
    unsigned char d_type;
    char d_name[];
};

struct rpc_reply {
    uint32_t err;
    uint32_t len;
    uint64_t v1;
    uint64_t v2;
    uint8_t *data;
    int fds[4];
    int nfds;
};

enum park_kind { PARK_IO = 1, PARK_SLEEP = 2, PARK_POLL = 3 };

struct parked_item {
    bool active;
    enum park_kind kind;
    struct seccomp_notif req;
    int sup_fd;
    short events;
    uint64_t deadline_ns;
};

static int g_rpc_fd = -1;
static int g_notif_fd = -1;
static pid_t g_target_pid = -1;
static pid_t g_bridge_pid = -1;
static FILE *g_log = NULL;
static const char *g_orig_exe = "/workspace/executable";
static bool g_allow_ro_mmap = false;

static int g_br_fd[MAX_FDS];
static int g_sup_fd[MAX_FDS];
static uint8_t g_is_reg[MAX_FDS];
static uint8_t g_is_so[MAX_FDS];

static struct parked_item g_parked[MAX_PARKED];
static uint64_t g_repark_deadline = 0;

struct tid_cache_entry { pid_t tid; int8_t same_group; };
static struct tid_cache_entry g_tid_cache[256];

static void bridge_log(const char *fmt, ...) {
    if (!g_log) return;
    va_list ap;
    va_start(ap, fmt);
    vfprintf(g_log, fmt, ap);
    va_end(ap);
    fflush(g_log);
}

static void forward_sig_handler(int sig) {
    if (g_target_pid > 1) (void)kill(g_target_pid, sig);
}

static uint64_t mono_ns_now(void) {
    struct timespec ts = {0, 0};
    (void)clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static bool is_target_thread(pid_t pid) {
    if (pid == g_target_pid) return true;
    size_t slot = ((unsigned int)pid) & 255U;
    if (g_tid_cache[slot].tid == pid && g_tid_cache[slot].same_group != 0)
        return g_tid_cache[slot].same_group > 0;
    int rc = (int)syscall(SYS_tgkill, g_target_pid, pid, 0);
    bool same = (rc == 0);
    g_tid_cache[slot].tid = pid;
    g_tid_cache[slot].same_group = same ? 1 : -1;
    return same;
}

static bool notif_valid(uint64_t id) {
    return ioctl(g_notif_fd, SECCOMP_IOCTL_NOTIF_ID_VALID, &id) == 0;
}

static void send_resp(uint64_t id, int64_t val, int err, uint32_t flags) {
    struct seccomp_notif_resp r;
    memset(&r, 0, sizeof r);
    r.id = id;
    r.val = val;
    r.error = err ? -err : 0;
    r.flags = flags;
    (void)ioctl(g_notif_fd, SECCOMP_IOCTL_NOTIF_SEND, &r);
}

static ssize_t vm_read(pid_t pid, uint64_t remote_addr, void *local, size_t len) {
    if (len == 0) return 0;
    if (remote_addr == 0) { errno = EFAULT; return -1; }
    struct iovec liov = { local, len };
    struct iovec riov = { (void *)(uintptr_t)remote_addr, len };
    return process_vm_readv(pid, &liov, 1, &riov, 1, 0);
}

static ssize_t vm_write(pid_t pid, uint64_t remote_addr, const void *local, size_t len) {
    if (len == 0) return 0;
    if (remote_addr == 0) { errno = EFAULT; return -1; }
    struct iovec liov = { (void *)local, len };
    struct iovec riov = { (void *)(uintptr_t)remote_addr, len };
    return process_vm_writev(pid, &liov, 1, &riov, 1, 0);
}

static int vm_read_cstr(pid_t pid, uint64_t addr, char *buf, size_t cap) {
    if (addr == 0) return -EFAULT;
    size_t off = 0;
    while (off < cap) {
        size_t page_rem = 4096 - ((addr + off) & 4095);
        size_t chunk = cap - off < page_rem ? cap - off : page_rem;
        ssize_t r = vm_read(pid, addr + off, buf + off, chunk);
        if (r <= 0) return -EFAULT;
        void *nul = memchr(buf + off, 0, (size_t)r);
        if (nul) return (int)((char *)nul - buf);
        off += (size_t)r;
    }
    buf[cap - 1] = 0;
    return -ENAMETOOLONG;
}

static void rewrite_proc_self(pid_t tid, const char *in, char *out, size_t cap) {
    if (strncmp(in, "/proc/self", 10) == 0 && (in[10] == '/' || in[10] == '\0')) {
        snprintf(out, cap, "/proc/%d%s", (int)g_target_pid, in + 10);
    } else if (strncmp(in, "/proc/thread-self", 17) == 0 && (in[17] == '/' || in[17] == '\0')) {
        snprintf(out, cap, "/proc/%d/task/%d%s", (int)g_target_pid, (int)tid, in + 17);
    } else {
        snprintf(out, cap, "%s", in);
    }
}

static bool is_loader_asset(const char *path) {
    if (strstr(path, ".so") != NULL) return true;
    if (strstr(path, "ld.so") != NULL) return true;
    if (strstr(path, "locale") != NULL || strstr(path, "gconv") != NULL) return true;
    if (strstr(path, "/lib/modules") != NULL || strstr(path, "lib/jvm") != NULL) return true;
    return false;
}

static int write_all_fd(int fd, const void *buf, size_t n) {
    const uint8_t *p = (const uint8_t *)buf;
    size_t off = 0;
    while (off < n) {
        ssize_t w = send(fd, p + off, n - off, MSG_NOSIGNAL);
        if (w < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        off += (size_t)w;
    }
    return 0;
}

static void free_reply(struct rpc_reply *rep) {
    if (rep->data) { free(rep->data); rep->data = NULL; }
    for (int i = 0; i < rep->nfds; ++i) {
        if (rep->fds[i] >= 0) { close(rep->fds[i]); rep->fds[i] = -1; }
    }
    rep->nfds = 0;
}

static int rpc_call(uint64_t op, uint64_t a, uint64_t b, uint64_t c,
                    const void *x, uint32_t xlen, const void *y, uint32_t ylen,
                    struct rpc_reply *out) {
    memset(out, 0, sizeof *out);
    for (int i = 0; i < 4; ++i) out->fds[i] = -1;
    uint8_t hdr[40];
    memcpy(hdr + 0, &op, 8);
    memcpy(hdr + 8, &a, 8);
    memcpy(hdr + 16, &b, 8);
    memcpy(hdr + 24, &c, 8);
    memcpy(hdr + 32, &xlen, 4);
    memcpy(hdr + 36, &ylen, 4);
    if (write_all_fd(g_rpc_fd, hdr, 40) < 0) return -1;
    if (xlen && write_all_fd(g_rpc_fd, x, xlen) < 0) return -1;
    if (ylen && write_all_fd(g_rpc_fd, y, ylen) < 0) return -1;

    uint8_t rhdr[24];
    size_t got = 0;
    while (got < 24) {
        struct iovec iov = { rhdr + got, 24 - got };
        char cbuf[CMSG_SPACE(4 * sizeof(int))];
        memset(cbuf, 0, sizeof cbuf);
        struct msghdr msg;
        memset(&msg, 0, sizeof msg);
        msg.msg_iov = &iov;
        msg.msg_iovlen = 1;
        if (got == 0) {
            msg.msg_control = cbuf;
            msg.msg_controllen = sizeof cbuf;
        }
        ssize_t r = recvmsg(g_rpc_fd, &msg, MSG_CMSG_CLOEXEC);
        if (r < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (r == 0) return -1;
        if (got == 0) {
            for (struct cmsghdr *cm = CMSG_FIRSTHDR(&msg); cm; cm = CMSG_NXTHDR(&msg, cm)) {
                if (cm->cmsg_level == SOL_SOCKET && cm->cmsg_type == SCM_RIGHTS) {
                    int n = (int)((cm->cmsg_len - CMSG_LEN(0)) / sizeof(int));
                    if (n > 4) n = 4;
                    memcpy(out->fds, CMSG_DATA(cm), (size_t)n * sizeof(int));
                    out->nfds = n;
                }
            }
        }
        got += (size_t)r;
    }
    memcpy(&out->err, rhdr + 0, 4);
    memcpy(&out->len, rhdr + 4, 4);
    memcpy(&out->v1, rhdr + 8, 8);
    memcpy(&out->v2, rhdr + 16, 8);
    if (out->len > 0) {
        out->data = malloc(out->len);
        if (!out->data) return -1;
        size_t roff = 0;
        while (roff < out->len) {
            ssize_t r = recv(g_rpc_fd, out->data + roff, out->len - roff, 0);
            if (r < 0) {
                if (errno == EINTR) continue;
                free_reply(out);
                return -1;
            }
            if (r == 0) { free_reply(out); return -1; }
            roff += (size_t)r;
        }
    }
    return 0;
}

static void drop_tg_slot(int tg) {
    if (tg < 0 || tg >= MAX_FDS) return;
    if (g_br_fd[tg] >= 0) {
        struct rpc_reply rep;
        if (rpc_call(5, (uint64_t)g_br_fd[tg], 0, 0, NULL, 0, NULL, 0, &rep) == 0)
            free_reply(&rep);
        g_br_fd[tg] = -1;
    }
    if (g_sup_fd[tg] >= 0) {
        close(g_sup_fd[tg]);
        g_sup_fd[tg] = -1;
    }
    g_is_reg[tg] = 0;
    g_is_so[tg] = 0;
}

static uint8_t probe_is_reg_fd(int sfd) {
    struct stat st;
    if (sfd >= 0 && fstat(sfd, &st) == 0)
        return (S_ISREG(st.st_mode) || S_ISDIR(st.st_mode)) ? 1 : 0;
    return 0;
}

/* Inject srcfd into target (transferring ownership of srcfd to g_sup_fd[tg]). */
static int inject_fd(uint64_t req_id, int srcfd, int brfd, bool cloexec,
                     bool exact_slot, int target_slot, bool finish_syscall, uint8_t is_so) {
    struct seccomp_notif_addfd add;
    memset(&add, 0, sizeof add);
    add.id = req_id;
    add.srcfd = (uint32_t)srcfd;
    add.newfd = exact_slot ? (uint32_t)target_slot : 0;
    add.flags = (exact_slot ? SECCOMP_ADDFD_FLAG_SETFD : 0) |
                (finish_syscall ? SECCOMP_ADDFD_FLAG_SEND : 0);
    add.newfd_flags = cloexec ? O_CLOEXEC : 0;
    int tg = ioctl(g_notif_fd, SECCOMP_IOCTL_NOTIF_ADDFD, &add);
    if (tg < 0) {
        int e = errno;
        struct rpc_reply cr;
        if (rpc_call(5, (uint64_t)brfd, 0, 0, NULL, 0, NULL, 0, &cr) == 0) free_reply(&cr);
        close(srcfd);
        return -e;
    }
    if (tg < MAX_FDS) {
        if (exact_slot && g_sup_fd[tg] >= 0) close(g_sup_fd[tg]);
        g_br_fd[tg] = brfd;
        g_sup_fd[tg] = srcfd;
        g_is_reg[tg] = probe_is_reg_fd(srcfd);
        g_is_so[tg] = is_so;
    } else {
        close(srcfd);
    }
    return tg;
}

static uint64_t map_dirfd(int dfd, int *err_out) {
    *err_out = 0;
    if (dfd == AT_FDCWD) return 0xffffffffffffff9cULL;
    if (dfd < 0 || dfd >= MAX_FDS || g_br_fd[dfd] < 0) {
        *err_out = EBADF;
        return 0;
    }
    return (uint64_t)g_br_fd[dfd];
}

static void fill_stat_from_obs(const uint8_t *obs, struct stat *st) {
    uint64_t w[12];
    memcpy(w, obs, sizeof w);
    memset(st, 0, sizeof *st);
    st->st_dev = (dev_t)w[0];
    st->st_ino = (ino_t)w[1];
    st->st_mode = (mode_t)w[2];
    st->st_nlink = (nlink_t)w[3];
    st->st_uid = (uid_t)w[4];
    st->st_gid = (gid_t)w[5];
    st->st_rdev = (dev_t)w[6];
    st->st_size = (off_t)w[7];
    st->st_blksize = 4096;
    st->st_blocks = (blkcnt_t)w[8];
    st->st_atim.tv_sec = (time_t)(w[9] / 1000000000ULL);
    st->st_atim.tv_nsec = (long)(w[9] % 1000000000ULL);
    st->st_mtim.tv_sec = (time_t)(w[10] / 1000000000ULL);
    st->st_mtim.tv_nsec = (long)(w[10] % 1000000000ULL);
    st->st_ctim.tv_sec = (time_t)(w[11] / 1000000000ULL);
    st->st_ctim.tv_nsec = (long)(w[11] % 1000000000ULL);
}

static void fill_statx_from_obs(const uint8_t *obs, struct statx *sx) {
    uint64_t w[12];
    memcpy(w, obs, sizeof w);
    memset(sx, 0, sizeof *sx);
    sx->stx_mask = STATX_BASIC_STATS | STATX_BTIME;
    sx->stx_blksize = 4096;
    sx->stx_nlink = (uint32_t)w[3];
    sx->stx_uid = (uint32_t)w[4];
    sx->stx_gid = (uint32_t)w[5];
    sx->stx_mode = (uint16_t)w[2];
    sx->stx_ino = w[1];
    sx->stx_size = w[7];
    sx->stx_blocks = w[8];
    sx->stx_dev_major = gnu_dev_major(w[0]);
    sx->stx_dev_minor = gnu_dev_minor(w[0]);
    sx->stx_rdev_major = gnu_dev_major(w[6]);
    sx->stx_rdev_minor = gnu_dev_minor(w[6]);
    sx->stx_atime.tv_sec = (int64_t)(w[9] / 1000000000ULL);
    sx->stx_atime.tv_nsec = (uint32_t)(w[9] % 1000000000ULL);
    sx->stx_mtime.tv_sec = (int64_t)(w[10] / 1000000000ULL);
    sx->stx_mtime.tv_nsec = (uint32_t)(w[10] % 1000000000ULL);
    sx->stx_ctime.tv_sec = (int64_t)(w[11] / 1000000000ULL);
    sx->stx_ctime.tv_nsec = (uint32_t)(w[11] % 1000000000ULL);
    sx->stx_btime = sx->stx_ctime;
}

static bool would_block_now(int tg_fd, short ev) {
    if (tg_fd < 0 || tg_fd >= MAX_FDS || g_is_reg[tg_fd]) return false;
    int sfd = g_sup_fd[tg_fd];
    if (sfd < 0) return false;
    int fl = fcntl(sfd, F_GETFL);
    if (fl >= 0 && (fl & O_NONBLOCK)) return false;
    struct pollfd pfd = { .fd = sfd, .events = ev, .revents = 0 };
    if (poll(&pfd, 1, 0) > 0) return false;
    return true;
}

static bool park_request(const struct seccomp_notif *req, enum park_kind kind,
                         int sup_fd, short ev, uint64_t deadline_ns) {
    for (int i = 0; i < MAX_PARKED; ++i) {
        if (!g_parked[i].active) {
            g_parked[i].active = true;
            g_parked[i].kind = kind;
            g_parked[i].req = *req;
            g_parked[i].sup_fd = sup_fd;
            g_parked[i].events = ev;
            g_parked[i].deadline_ns = deadline_ns;
            return true;
        }
    }
    return false;
}

static int parse_sockaddr_in(pid_t pid, uint64_t addr_ptr, uint32_t addrlen,
                             uint64_t *kind_out, uint64_t *port_out, char *upath, uint32_t *ulen) {
    *ulen = 0;
    struct sockaddr_storage ss;
    memset(&ss, 0, sizeof ss);
    if (addrlen > sizeof ss) addrlen = sizeof ss;
    if (addrlen < 2 || vm_read(pid, addr_ptr, &ss, addrlen) < 0) return -EFAULT;
    if (ss.ss_family == AF_INET) {
        if (addrlen < sizeof(struct sockaddr_in)) return -EINVAL;
        struct sockaddr_in *in = (struct sockaddr_in *)&ss;
        *kind_out = 0;
        *port_out = ntohs(in->sin_port);
        memcpy(upath, &in->sin_addr.s_addr, 4);
        *ulen = 4;
        return 0;
    }
    if (ss.ss_family == AF_INET6) {
        if (addrlen < sizeof(struct sockaddr_in6)) return -EINVAL;
        struct sockaddr_in6 *in6 = (struct sockaddr_in6 *)&ss;
        *kind_out = 2;
        *port_out = ntohs(in6->sin6_port);
        memcpy(upath, &in6->sin6_addr, 16);
        *ulen = 16;
        return 0;
    }
    if (ss.ss_family == AF_UNIX) {
        struct sockaddr_un *un = (struct sockaddr_un *)&ss;
        *kind_out = 1;
        *port_out = 0;
        size_t maxu = addrlen > offsetof(struct sockaddr_un, sun_path)
                        ? addrlen - offsetof(struct sockaddr_un, sun_path) : 0;
        if (maxu > 108) maxu = 108;
        size_t l = strnlen(un->sun_path, maxu);
        memcpy(upath, un->sun_path, l);
        upath[l] = 0;
        *ulen = (uint32_t)l;
        return 0;
    }
    return -EAFNOSUPPORT;
}

static int write_sockaddr_out(pid_t pid, uint64_t addr_ptr, uint64_t len_ptr,
                              uint64_t kind, uint64_t port, const uint8_t *data, uint32_t dlen) {
    if (addr_ptr == 0 || len_ptr == 0) return 0;
    socklen_t cap = 0;
    if (vm_read(pid, len_ptr, &cap, sizeof cap) < 0) return -EFAULT;
    struct sockaddr_storage ss;
    memset(&ss, 0, sizeof ss);
    socklen_t actual = 0;
    if (kind == 0) {
        struct sockaddr_in *in = (struct sockaddr_in *)&ss;
        in->sin_family = AF_INET;
        in->sin_port = htons((uint16_t)port);
        if (dlen >= 4 && data) memcpy(&in->sin_addr.s_addr, data, 4);
        else in->sin_addr.s_addr = htonl(INADDR_LOOPBACK);
        actual = sizeof *in;
    } else if (kind == 2) {
        struct sockaddr_in6 *in6 = (struct sockaddr_in6 *)&ss;
        in6->sin6_family = AF_INET6;
        in6->sin6_port = htons((uint16_t)port);
        if (dlen >= 16 && data) memcpy(&in6->sin6_addr, data, 16);
        actual = sizeof *in6;
    } else {
        struct sockaddr_un *un = (struct sockaddr_un *)&ss;
        un->sun_family = AF_UNIX;
        size_t l = dlen < sizeof(un->sun_path) - 1 ? dlen : sizeof(un->sun_path) - 1;
        if (l && data) memcpy(un->sun_path, data, l);
        actual = (socklen_t)(offsetof(struct sockaddr_un, sun_path) + l + 1);
    }
    socklen_t to_copy = cap < actual ? cap : actual;
    if (to_copy && vm_write(pid, addr_ptr, &ss, to_copy) < 0) return -EFAULT;
    if (vm_write(pid, len_ptr, &actual, sizeof actual) < 0) return -EFAULT;
    return 0;
}

static void handle_notif(const struct seccomp_notif *req, bool from_park);

static void do_stream_rw(const struct seccomp_notif *req, bool is_write, bool has_off,
                         int tg_fd, uint64_t buf_addr, size_t count, uint64_t offset, bool from_park) {
    if (tg_fd < 0 || tg_fd >= MAX_FDS || g_br_fd[tg_fd] < 0) {
        /* Unmapped kernel fd (eventfd, timerfd, signalfd) -> let kernel execute */
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    if (!has_off && !from_park && would_block_now(tg_fd, is_write ? POLLOUT : POLLIN)) {
        if (park_request(req, PARK_IO, g_sup_fd[tg_fd], is_write ? POLLOUT : POLLIN, 0))
            return;
    }
    int br = g_br_fd[tg_fd];
    bool reg = g_is_reg[tg_fd] != 0;
    size_t total = 0;
    uint8_t *tmp = malloc(CHUNK_MAX);
    if (!tmp) { send_resp(req->id, 0, ENOMEM, 0); return; }

    if (count == 0) {
        struct rpc_reply rep;
        uint64_t op = is_write ? (has_off ? 3 : 1) : (has_off ? 2 : 0);
        if (rpc_call(op, (uint64_t)br, 0, offset, NULL, 0, NULL, 0, &rep) < 0) {
            free(tmp); send_resp(req->id, 0, EIO, 0); return;
        }
        int err = (int)rep.err;
        free_reply(&rep);
        free(tmp);
        send_resp(req->id, 0, err, 0);
        return;
    }

    while (total < count) {
        size_t chunk = count - total;
        if (chunk > CHUNK_MAX) chunk = CHUNK_MAX;
        struct rpc_reply rep;
        if (is_write) {
            if (vm_read(req->pid, buf_addr + total, tmp, chunk) < 0) {
                free(tmp);
                send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : EFAULT, 0);
                return;
            }
            uint64_t op = has_off ? 3 : 1;
            if (rpc_call(op, (uint64_t)br, 0, offset + total, tmp, (uint32_t)chunk, NULL, 0, &rep) < 0) {
                free(tmp); send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : EIO, 0); return;
            }
            if (rep.err != 0) {
                int e = (int)rep.err;
                free_reply(&rep); free(tmp);
                send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : e, 0);
                return;
            }
            size_t k = (size_t)rep.v1;
            free_reply(&rep);
            total += k;
            if (!reg || k < chunk) break;
        } else {
            uint64_t op = has_off ? 2 : 0;
            if (rpc_call(op, (uint64_t)br, chunk, offset + total, NULL, 0, NULL, 0, &rep) < 0) {
                free(tmp); send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : EIO, 0); return;
            }
            if (rep.err != 0) {
                int e = (int)rep.err;
                free_reply(&rep); free(tmp);
                send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : e, 0);
                return;
            }
            size_t k = rep.len;
            if (k > 0 && vm_write(req->pid, buf_addr + total, rep.data, k) < 0) {
                free_reply(&rep); free(tmp);
                send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : EFAULT, 0);
                return;
            }
            free_reply(&rep);
            total += k;
            if (!reg || k < chunk || k == 0) break;
        }
    }
    free(tmp);
    send_resp(req->id, (int64_t)total, 0, 0);
}

static void do_iov_rw(const struct seccomp_notif *req, bool is_write, bool has_off,
                      int tg_fd, uint64_t iov_addr, int iovcnt, uint64_t offset, bool from_park) {
    if (tg_fd < 0 || tg_fd >= MAX_FDS || g_br_fd[tg_fd] < 0) {
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    if (iovcnt < 0 || iovcnt > 1024) { send_resp(req->id, 0, EINVAL, 0); return; }
    if (iovcnt == 0) { send_resp(req->id, 0, 0, 0); return; }
    if (!has_off && !from_park && would_block_now(tg_fd, is_write ? POLLOUT : POLLIN)) {
        if (park_request(req, PARK_IO, g_sup_fd[tg_fd], is_write ? POLLOUT : POLLIN, 0))
            return;
    }
    struct iovec *iovs = calloc((size_t)iovcnt, sizeof *iovs);
    if (!iovs) { send_resp(req->id, 0, ENOMEM, 0); return; }
    if (vm_read(req->pid, iov_addr, iovs, (size_t)iovcnt * sizeof *iovs) < 0) {
        free(iovs); send_resp(req->id, 0, EFAULT, 0); return;
    }
    int br = g_br_fd[tg_fd];
    bool reg = g_is_reg[tg_fd] != 0;
    uint8_t *tmp = malloc(CHUNK_MAX);
    if (!tmp) { free(iovs); send_resp(req->id, 0, ENOMEM, 0); return; }
    size_t grand_total = 0;
    int final_err = 0;
    for (int i = 0; i < iovcnt; ++i) {
        size_t len = iovs[i].iov_len;
        uint64_t base = (uint64_t)(uintptr_t)iovs[i].iov_base;
        size_t sub = 0;
        while (sub < len) {
            size_t chunk = len - sub > CHUNK_MAX ? CHUNK_MAX : len - sub;
            struct rpc_reply rep;
            if (is_write) {
                if (vm_read(req->pid, base + sub, tmp, chunk) < 0) { final_err = EFAULT; goto done; }
                if (rpc_call(has_off ? 3 : 1, (uint64_t)br, 0, offset + grand_total, tmp, (uint32_t)chunk, NULL, 0, &rep) < 0) {
                    final_err = EIO; goto done;
                }
                if (rep.err != 0) { final_err = (int)rep.err; free_reply(&rep); goto done; }
                size_t k = (size_t)rep.v1;
                free_reply(&rep);
                sub += k; grand_total += k;
                if (k < chunk) goto done;
            } else {
                if (rpc_call(has_off ? 2 : 0, (uint64_t)br, chunk, offset + grand_total, NULL, 0, NULL, 0, &rep) < 0) {
                    final_err = EIO; goto done;
                }
                if (rep.err != 0) { final_err = (int)rep.err; free_reply(&rep); goto done; }
                size_t k = rep.len;
                if (k > 0 && vm_write(req->pid, base + sub, rep.data, k) < 0) {
                    free_reply(&rep); final_err = EFAULT; goto done;
                }
                free_reply(&rep);
                sub += k; grand_total += k;
                if (!reg || k < chunk || k == 0) goto done;
            }
        }
        if (!is_write && !reg && grand_total > 0) break;
    }
done:
    free(tmp);
    free(iovs);
    if (grand_total > 0) send_resp(req->id, (int64_t)grand_total, 0, 0);
    else send_resp(req->id, 0, final_err, 0);
}

static void handle_open_common(const struct seccomp_notif *req, int dfd, uint64_t path_addr,
                               int flags, mode_t mode) {
    int derr = 0;
    uint64_t br_dfd = map_dirfd(dfd, &derr);
    if (derr) { send_resp(req->id, 0, derr, 0); return; }
    char raw_path[PATH_MAX], path[PATH_MAX];
    int plen = vm_read_cstr(req->pid, path_addr, raw_path, sizeof raw_path);
    if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
    if ((flags & O_TMPFILE) == O_TMPFILE || (flags & O_PATH)) {
        bridge_log("NOTE openat special flags=0x%x path=%s\n", flags, raw_path);
        if ((flags & O_TMPFILE) == O_TMPFILE || ((flags & O_PATH) && (flags & O_NOFOLLOW))) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
    }
    rewrite_proc_self(req->pid, raw_path, path, sizeof path);
    size_t rlen = strlen(path);
    /* Force O_CLOEXEC inside bridge_fd itself; pass user's O_CLOEXEC to ADDFD */
    uint64_t br_flags = (uint64_t)(flags | O_CLOEXEC);
    struct rpc_reply rep;
    if (rpc_call(12, br_dfd, br_flags, (uint64_t)(mode & 07777), path, (uint32_t)rlen, NULL, 0, &rep) < 0) {
        send_resp(req->id, 0, EIO, 0); return;
    }
    if (rep.err != 0 || rep.nfds < 1) {
        int e = rep.err ? (int)rep.err : EIO;
        free_reply(&rep);
        send_resp(req->id, 0, e, 0);
        return;
    }
    int srcfd = rep.fds[0];
    rep.fds[0] = -1;
    int brfd = (int)rep.v1;
    free_reply(&rep);
    int tg = inject_fd(req->id, srcfd, brfd, (flags & O_CLOEXEC) != 0, false, 0, true,
                       is_loader_asset(path) ? 1 : 0);
    if (tg < 0) send_resp(req->id, 0, -tg, 0);
}

static void handle_stat_common(const struct seccomp_notif *req, int dfd, uint64_t path_addr,
                               int at_flags, uint64_t out_addr, bool is_statx, bool is_fstat) {
    struct rpc_reply rep;
    if (is_fstat) {
        if (dfd < 0 || dfd >= MAX_FDS || g_br_fd[dfd] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        if (rpc_call(11, (uint64_t)g_br_fd[dfd], 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
    } else {
        char raw_path[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, path_addr, raw_path, sizeof raw_path);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        if (plen == 0 && (at_flags & AT_EMPTY_PATH)) {
            handle_stat_common(req, dfd, 0, 0, out_addr, is_statx, true);
            return;
        }
        int derr = 0;
        uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        rewrite_proc_self(req->pid, raw_path, path, sizeof path);
        uint64_t follow = (at_flags & AT_SYMLINK_NOFOLLOW) ? 0 : 1;
        if (rpc_call(18, br_dfd, follow, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
    }
    if (rep.err != 0 || rep.len < 96) {
        int e = rep.err ? (int)rep.err : EIO;
        free_reply(&rep);
        send_resp(req->id, 0, e, 0);
        return;
    }
    int werr = 0;
    if (is_statx) {
        struct statx sx;
        fill_statx_from_obs(rep.data, &sx);
        if (vm_write(req->pid, out_addr, &sx, sizeof sx) < 0) werr = EFAULT;
    } else {
        struct stat st;
        fill_stat_from_obs(rep.data, &st);
        if (vm_write(req->pid, out_addr, &st, sizeof st) < 0) werr = EFAULT;
    }
    free_reply(&rep);
    send_resp(req->id, 0, werr, 0);
}

static void handle_poll_common(const struct seccomp_notif *req, struct pollfd *ufds, nfds_t nfds,
                               int64_t timeout_ms, bool from_park) {
    /* If any fd is unmapped (e.g. epoll/timerfd/eventfd), let kernel poll directly */
    for (nfds_t i = 0; i < nfds; ++i) {
        int fd = ufds[i].fd;
        if (fd >= 0 && (fd >= MAX_FDS || g_br_fd[fd] < 0)) {
            free(ufds);
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
    }
    uint8_t *req_buf = calloc(nfds ? nfds : 1, 8);
    if (!req_buf) { free(ufds); send_resp(req->id, 0, ENOMEM, 0); return; }
    for (nfds_t i = 0; i < nfds; ++i) {
        uint32_t bfd = ufds[i].fd < 0 ? 0xffffffffU : (uint32_t)g_br_fd[ufds[i].fd];
        uint32_t ev = (uint32_t)(uint16_t)ufds[i].events;
        memcpy(req_buf + 8 * i, &bfd, 4);
        memcpy(req_buf + 8 * i + 4, &ev, 4);
    }
    struct rpc_reply rep;
    if (rpc_call(10, 0, 1, 0, req_buf, (uint32_t)(8 * nfds), NULL, 0, &rep) < 0) {
        free(req_buf); free(ufds); send_resp(req->id, 0, EIO, 0); return;
    }
    free(req_buf);
    if (rep.err != 0) {
        int e = (int)rep.err;
        free_reply(&rep); free(ufds);
        send_resp(req->id, 0, e, 0);
        return;
    }
    int ready = 0;
    for (nfds_t i = 0; i < nfds && 4 * (i + 1) <= rep.len; ++i) {
        uint32_t rev = 0;
        memcpy(&rev, rep.data + 4 * i, 4);
        ufds[i].revents = (short)rev;
        if (ufds[i].fd >= 0 && rev != 0) ready++;
    }
    free_reply(&rep);
    if (ready == 0 && timeout_ms != 0 && !from_park) {
        uint64_t dl = g_repark_deadline ? g_repark_deadline :
                      (timeout_ms < 0 ? UINT64_MAX : mono_ns_now() + (uint64_t)timeout_ms * 1000000ULL);
        int sfd = (nfds == 1 && ufds[0].fd >= 0) ? g_sup_fd[ufds[0].fd] : -1;
        short pev = (nfds == 1 && ufds[0].fd >= 0) ? ufds[0].events : 0;
        if (park_request(req, PARK_POLL, sfd, pev, dl)) {
            free(ufds);
            return;
        }
    }
    if (req->data.nr == SYS_poll || req->data.nr == SYS_ppoll) {
        if (nfds > 0 && vm_write(req->pid, req->data.args[0], ufds, nfds * sizeof *ufds) < 0) {
            free(ufds); send_resp(req->id, 0, EFAULT, 0); return;
        }
        free(ufds);
        send_resp(req->id, ready, 0, 0);
        return;
    }
    /* select / pselect6 reconstruction */
    int maxfd = (int)req->data.args[0];
    size_t set_bytes = (size_t)((maxfd + 63) / 64) * 8;
    uint8_t rset[128] = {0}, wset[128] = {0}, eset[128] = {0};
    int total_bits = 0;
    for (nfds_t i = 0; i < nfds; ++i) {
        int fd = ufds[i].fd;
        short rv = ufds[i].revents;
        if (fd < 0 || fd >= 1024) continue;
        if ((ufds[i].events & POLLIN) && (rv & (POLLIN | POLLHUP | POLLERR))) {
            rset[fd / 8] |= (uint8_t)(1U << (fd % 8)); total_bits++;
        }
        if ((ufds[i].events & POLLOUT) && (rv & (POLLOUT | POLLERR))) {
            wset[fd / 8] |= (uint8_t)(1U << (fd % 8)); total_bits++;
        }
        if ((ufds[i].events & POLLPRI) && (rv & POLLPRI)) {
            eset[fd / 8] |= (uint8_t)(1U << (fd % 8)); total_bits++;
        }
    }
    free(ufds);
    if (set_bytes > 128) set_bytes = 128;
    if (req->data.args[1] && vm_write(req->pid, req->data.args[1], rset, set_bytes) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
    if (req->data.args[2] && vm_write(req->pid, req->data.args[2], wset, set_bytes) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
    if (req->data.args[3] && vm_write(req->pid, req->data.args[3], eset, set_bytes) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
    send_resp(req->id, total_bits, 0, 0);
}

static void handle_notif(const struct seccomp_notif *req, bool from_park) {
    if (!is_target_thread(req->pid)) {
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    const __u64 *a = req->data.args;
    struct rpc_reply rep;
    switch (req->data.nr) {
    case SYS_mmap: {
        int prot = (int)a[2], flags = (int)a[3], fd = (int)a[4];
        if ((flags & MAP_ANONYMOUS) || (prot & PROT_EXEC) || (flags & MAP_DENYWRITE) ||
            (fd >= 0 && fd < MAX_FDS && g_is_so[fd])) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        if (g_allow_ro_mmap && !(flags & MAP_SHARED) && !(prot & PROT_WRITE)) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        bridge_log("MMAP_FILE_REJECT fd=%d prot=0x%x flags=0x%x\n", fd, prot, flags);
        send_resp(req->id, 0, ENODEV, 0);
        return;
    }
    case SYS_read:
        do_stream_rw(req, false, false, (int)a[0], a[1], (size_t)a[2], 0, from_park);
        return;
    case SYS_write:
        do_stream_rw(req, true, false, (int)a[0], a[1], (size_t)a[2], 0, from_park);
        return;
    case SYS_pread64:
        do_stream_rw(req, false, true, (int)a[0], a[1], (size_t)a[2], a[3], from_park);
        return;
    case SYS_pwrite64:
        do_stream_rw(req, true, true, (int)a[0], a[1], (size_t)a[2], a[3], from_park);
        return;
    case SYS_readv:
        do_iov_rw(req, false, false, (int)a[0], a[1], (int)a[2], 0, from_park);
        return;
    case SYS_writev:
        do_iov_rw(req, true, false, (int)a[0], a[1], (int)a[2], 0, from_park);
        return;
    case SYS_preadv:
    case SYS_preadv2: {
        bool has_off = (int64_t)a[3] != -1;
        do_iov_rw(req, false, has_off, (int)a[0], a[1], (int)a[2], has_off ? a[3] : 0, from_park);
        return;
    }
    case SYS_pwritev:
    case SYS_pwritev2: {
        bool has_off = (int64_t)a[3] != -1;
        do_iov_rw(req, true, has_off, (int)a[0], a[1], (int)a[2], has_off ? a[3] : 0, from_park);
        return;
    }
    case SYS_lseek: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, EBADF, 0); return;
        }
        if (rpc_call(4, a[1], (uint64_t)g_br_fd[tg], a[2], NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; uint64_t pos = rep.v1; free_reply(&rep);
        send_resp(req->id, (int64_t)pos, e, 0);
        return;
    }
    case SYS_close: {
        int tg = (int)a[0];
        if (tg >= 0 && tg < MAX_FDS && g_br_fd[tg] >= 0) drop_tg_slot(tg);
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    case SYS_close_range: {
        unsigned int first = (unsigned int)a[0], last = (unsigned int)a[1], fl = (unsigned int)a[2];
        if (first <= last) {
            unsigned int hi = last >= MAX_FDS ? MAX_FDS - 1 : last;
            for (unsigned int fd = first; fd <= hi; ++fd) {
                if (g_br_fd[fd] < 0) continue;
                if (fl & CLOSE_RANGE_CLOEXEC) {
                    if (rpc_call(8, (uint64_t)g_br_fd[fd], 1, 0, NULL, 0, NULL, 0, &rep) == 0) free_reply(&rep);
                } else if (!(fl & CLOSE_RANGE_UNSHARE)) {
                    drop_tg_slot((int)fd);
                }
            }
        }
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    case SYS_dup:
    case SYS_dup2:
    case SYS_dup3: {
        int oldfd = (int)a[0];
        if (oldfd < 0 || oldfd >= MAX_FDS || g_br_fd[oldfd] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        bool exact = (req->data.nr != SYS_dup);
        int newfd = exact ? (int)a[1] : 0;
        int fl = (req->data.nr == SYS_dup3) ? (int)a[2] : 0;
        if (req->data.nr == SYS_dup3 && oldfd == newfd) { send_resp(req->id, 0, EINVAL, 0); return; }
        if (req->data.nr == SYS_dup2 && oldfd == newfd) { send_resp(req->id, newfd, 0, 0); return; }
        if (exact && (newfd < 0 || newfd >= MAX_FDS)) { send_resp(req->id, 0, EBADF, 0); return; }
        if (exact && g_br_fd[newfd] >= 0) drop_tg_slot(newfd);
        if (rpc_call(33, (uint64_t)g_br_fd[oldfd], 0, 1, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0 || rep.nfds < 1) {
            int e = rep.err ? (int)rep.err : EIO;
            free_reply(&rep); send_resp(req->id, 0, e, 0); return;
        }
        int sfd = rep.fds[0]; rep.fds[0] = -1; int br = (int)rep.v1; free_reply(&rep);
        int tg = inject_fd(req->id, sfd, br, (fl & O_CLOEXEC) != 0, exact, newfd, true, g_is_so[oldfd]);
        if (tg < 0) send_resp(req->id, 0, -tg, 0);
        return;
    }
    case SYS_fcntl: {
        int tg = (int)a[0], cmd = (int)a[1];
        uint64_t arg = a[2];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        if (cmd == F_DUPFD || cmd == F_DUPFD_CLOEXEC) {
            int minfd = (int)arg;
            if (minfd < 0 || minfd >= MAX_FDS) { send_resp(req->id, 0, EINVAL, 0); return; }
            int slot = -1;
            char pbuf[64];
            for (int k = minfd; k < MAX_FDS; ++k) {
                if (g_br_fd[k] >= 0) continue;
                snprintf(pbuf, sizeof pbuf, "/proc/%d/fd/%d", (int)g_target_pid, k);
                if (access(pbuf, F_OK) != 0) { slot = k; break; }
            }
            if (slot < 0) { send_resp(req->id, 0, EMFILE, 0); return; }
            if (rpc_call(33, (uint64_t)g_br_fd[tg], 0, 1, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
            if (rep.err != 0 || rep.nfds < 1) {
                int e = rep.err ? (int)rep.err : EIO;
                free_reply(&rep); send_resp(req->id, 0, e, 0); return;
            }
            int sfd = rep.fds[0]; rep.fds[0] = -1; int br = (int)rep.v1; free_reply(&rep);
            int res = inject_fd(req->id, sfd, br, cmd == F_DUPFD_CLOEXEC, true, slot, true, g_is_so[tg]);
            if (res < 0) send_resp(req->id, 0, -res, 0);
            return;
        }
        if (cmd == F_SETFD) {
            if (rpc_call(8, (uint64_t)g_br_fd[tg], (arg & FD_CLOEXEC) ? 1 : 0, 0, NULL, 0, NULL, 0, &rep) == 0)
                free_reply(&rep);
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        if (cmd == F_SETFL) {
            if (rpc_call(7, (uint64_t)g_br_fd[tg], (arg & O_NONBLOCK) ? 1 : 0, 0, NULL, 0, NULL, 0, &rep) == 0)
                free_reply(&rep);
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    case SYS_pipe:
    case SYS_pipe2: {
        int fl = (req->data.nr == SYS_pipe2) ? (int)a[1] : 0;
        if (rpc_call(9, (fl & O_NONBLOCK) ? 1 : 0, 1, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0 || rep.nfds < 2) {
            int e = rep.err ? (int)rep.err : EIO;
            free_reply(&rep); send_resp(req->id, 0, e, 0); return;
        }
        int s0 = rep.fds[0], s1 = rep.fds[1];
        rep.fds[0] = rep.fds[1] = -1;
        int b0 = (int)rep.v1, b1 = (int)rep.v2;
        free_reply(&rep);
        int t0 = inject_fd(req->id, s0, b0, (fl & O_CLOEXEC) != 0, false, 0, false, 0);
        if (t0 < 0) {
            struct rpc_reply cr; if (rpc_call(5, (uint64_t)b1, 0, 0, NULL, 0, NULL, 0, &cr) == 0) free_reply(&cr);
            close(s1); send_resp(req->id, 0, -t0, 0); return;
        }
        int t1 = inject_fd(req->id, s1, b1, (fl & O_CLOEXEC) != 0, false, 0, false, 0);
        if (t1 < 0) { drop_tg_slot(t0); send_resp(req->id, 0, -t1, 0); return; }
        int pair[2] = { t0, t1 };
        if (vm_write(req->pid, a[0], pair, sizeof pair) < 0) {
            drop_tg_slot(t0); drop_tg_slot(t1);
            send_resp(req->id, 0, EFAULT, 0); return;
        }
        send_resp(req->id, 0, 0, 0);
        return;
    }
    case SYS_open:
        handle_open_common(req, AT_FDCWD, a[0], (int)a[1], (mode_t)a[2]);
        return;
    case SYS_creat:
        handle_open_common(req, AT_FDCWD, a[0], O_CREAT | O_WRONLY | O_TRUNC, (mode_t)a[1]);
        return;
    case SYS_openat:
        handle_open_common(req, (int)a[0], a[1], (int)a[2], (mode_t)a[3]);
        return;
    case SYS_openat2: {
        uint64_t how[3] = {0, 0, 0};
        if (a[3] < 24 || vm_read(req->pid, a[2], how, 24) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        if (how[2] != 0) {
            bridge_log("NOTE openat2 resolve=0x%llx\n", (unsigned long long)how[2]);
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        handle_open_common(req, (int)a[0], a[1], (int)how[0], (mode_t)how[1]);
        return;
    }
    case SYS_fstat:
        handle_stat_common(req, (int)a[0], 0, 0, a[1], false, true);
        return;
    case SYS_stat:
        handle_stat_common(req, AT_FDCWD, a[0], 0, a[1], false, false);
        return;
    case SYS_lstat:
        handle_stat_common(req, AT_FDCWD, a[0], AT_SYMLINK_NOFOLLOW, a[1], false, false);
        return;
    case SYS_newfstatat:
        handle_stat_common(req, (int)a[0], a[1], (int)a[3], a[2], false, false);
        return;
    case SYS_statx:
        handle_stat_common(req, (int)a[0], a[1], (int)a[2], a[4], true, false);
        return;
    case SYS_getdents64: {
        int tg = (int)a[0];
        size_t cap = (size_t)a[2];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        if (cap < 32) { send_resp(req->id, 0, EINVAL, 0); return; }
        uint64_t max_e = cap / 280;
        if (max_e == 0) max_e = 1;
        if (max_e > 128) max_e = 128;
        if (rpc_call(35, (uint64_t)g_br_fd[tg], max_e, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        if (rep.v1 == 0 || rep.len == 0) { free_reply(&rep); send_resp(req->id, 0, 0, 0); return; }
        uint8_t *kbuf = calloc(1, cap);
        if (!kbuf) { free_reply(&rep); send_resp(req->id, 0, ENOMEM, 0); return; }
        size_t rpos = 0, wpos = 0;
        for (uint64_t i = 0; i < rep.v1 && rpos + 13 <= rep.len; ++i) {
            uint64_t ino = 0; memcpy(&ino, rep.data + rpos, 8);
            uint8_t dt = rep.data[rpos + 8];
            uint32_t nlen = 0; memcpy(&nlen, rep.data + rpos + 9, 4);
            rpos += 13;
            if (rpos + nlen > rep.len) break;
            size_t reclen = (19 + nlen + 1 + 7) & ~(size_t)7;
            if (wpos + reclen > cap) break;
            struct linux_dirent64_raw *d = (struct linux_dirent64_raw *)(kbuf + wpos);
            d->d_ino = ino;
            d->d_off = (int64_t)(wpos + reclen);
            d->d_reclen = (unsigned short)reclen;
            d->d_type = dt;
            memcpy(d->d_name, rep.data + rpos, nlen);
            d->d_name[nlen] = 0;
            rpos += nlen;
            wpos += reclen;
        }
        free_reply(&rep);
        int werr = (wpos > 0 && vm_write(req->pid, a[1], kbuf, wpos) < 0) ? EFAULT : 0;
        free(kbuf);
        send_resp(req->id, werr ? 0 : (int64_t)wpos, werr, 0);
        return;
    }
    case SYS_mkdir:
    case SYS_mkdirat: {
        int dfd = (req->data.nr == SYS_mkdir) ? AT_FDCWD : (int)a[0];
        uint64_t paddr = (req->data.nr == SYS_mkdir) ? a[0] : a[1];
        uint64_t mode = (req->data.nr == SYS_mkdir) ? a[1] : a[2];
        int derr = 0; uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, paddr, raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(13, br_dfd, mode & 07777, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_mknod:
    case SYS_mknodat: {
        int dfd = (req->data.nr == SYS_mknod) ? AT_FDCWD : (int)a[0];
        uint64_t paddr = (req->data.nr == SYS_mknod) ? a[0] : a[1];
        mode_t mode = (mode_t)((req->data.nr == SYS_mknod) ? a[1] : a[2]);
        if ((mode & S_IFMT) != S_IFIFO) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        int derr = 0; uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, paddr, raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(74, br_dfd, mode & 07777, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_getxattr:
    case SYS_lgetxattr:
    case SYS_fgetxattr: {
        bool is_fd = (req->data.nr == SYS_fgetxattr);
        bool flw = (req->data.nr != SYS_lgetxattr);
        uint64_t farg = 0;
        char raw_p[PATH_MAX], path[PATH_MAX];
        uint32_t plen = 0;
        if (is_fd) {
            int tg = (int)a[0];
            if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
                send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
            }
            farg = 1ULL + (uint64_t)g_br_fd[tg];
        } else {
            int r = vm_read_cstr(req->pid, a[0], raw_p, sizeof raw_p);
            if (r < 0) { send_resp(req->id, 0, -r, 0); return; }
            rewrite_proc_self(req->pid, raw_p, path, sizeof path);
            plen = (uint32_t)strlen(path);
        }
        char name[256];
        int nlen = vm_read_cstr(req->pid, a[1], name, sizeof name);
        if (nlen < 0) { send_resp(req->id, 0, -nlen, 0); return; }
        if (rpc_call(75, farg, flw ? 1 : 0, 0, is_fd ? NULL : path, plen, name, (uint32_t)nlen, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        size_t cap = (size_t)a[3];
        uint32_t vlen = rep.len;
        if (cap == 0) { free_reply(&rep); send_resp(req->id, (int64_t)vlen, 0, 0); return; }
        if (vlen > cap) { free_reply(&rep); send_resp(req->id, 0, ERANGE, 0); return; }
        int werr = (vlen > 0 && vm_write(req->pid, a[2], rep.data, vlen) < 0) ? EFAULT : 0;
        free_reply(&rep);
        send_resp(req->id, werr ? 0 : (int64_t)vlen, werr, 0);
        return;
    }
    case SYS_listxattr:
    case SYS_llistxattr:
    case SYS_flistxattr: {
        bool is_fd = (req->data.nr == SYS_flistxattr);
        bool flw = (req->data.nr != SYS_llistxattr);
        uint64_t farg = 0;
        char raw_p[PATH_MAX], path[PATH_MAX];
        uint32_t plen = 0;
        if (is_fd) {
            int tg = (int)a[0];
            if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
                send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
            }
            farg = 1ULL + (uint64_t)g_br_fd[tg];
        } else {
            int r = vm_read_cstr(req->pid, a[0], raw_p, sizeof raw_p);
            if (r < 0) { send_resp(req->id, 0, -r, 0); return; }
            rewrite_proc_self(req->pid, raw_p, path, sizeof path);
            plen = (uint32_t)strlen(path);
        }
        if (rpc_call(77, farg, flw ? 1 : 0, 0, is_fd ? NULL : path, plen, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        size_t cap = (size_t)a[2];
        uint32_t vlen = rep.len;
        if (cap == 0) { free_reply(&rep); send_resp(req->id, (int64_t)vlen, 0, 0); return; }
        if (vlen > cap) { free_reply(&rep); send_resp(req->id, 0, ERANGE, 0); return; }
        int werr = (vlen > 0 && vm_write(req->pid, a[1], rep.data, vlen) < 0) ? EFAULT : 0;
        free_reply(&rep);
        send_resp(req->id, werr ? 0 : (int64_t)vlen, werr, 0);
        return;
    }
    case SYS_setxattr:
    case SYS_lsetxattr:
    case SYS_fsetxattr:
    case SYS_removexattr:
    case SYS_lremovexattr:
    case SYS_fremovexattr: {
        bool is_rm = (req->data.nr == SYS_removexattr || req->data.nr == SYS_lremovexattr || req->data.nr == SYS_fremovexattr);
        bool is_fd = (req->data.nr == SYS_fsetxattr || req->data.nr == SYS_fremovexattr);
        bool flw = (req->data.nr != SYS_lsetxattr && req->data.nr != SYS_lremovexattr);
        uint64_t farg = 0;
        char raw_p[PATH_MAX], path[PATH_MAX];
        uint32_t plen = 0;
        if (is_fd) {
            int tg = (int)a[0];
            if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
                send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
            }
            farg = 1ULL + (uint64_t)g_br_fd[tg];
        } else {
            int r = vm_read_cstr(req->pid, a[0], raw_p, sizeof raw_p);
            if (r < 0) { send_resp(req->id, 0, -r, 0); return; }
            rewrite_proc_self(req->pid, raw_p, path, sizeof path);
            plen = (uint32_t)strlen(path);
        }
        char name[256];
        int nlen = vm_read_cstr(req->pid, a[1], name, sizeof name);
        if (nlen < 0) { send_resp(req->id, 0, -nlen, 0); return; }
        uint32_t xlen = 4 + plen + (uint32_t)nlen;
        uint8_t *xbuf = malloc(xlen);
        if (!xbuf) { send_resp(req->id, 0, ENOMEM, 0); return; }
        memcpy(xbuf, &plen, 4);
        if (plen) memcpy(xbuf + 4, path, plen);
        memcpy(xbuf + 4 + plen, name, (size_t)nlen);
        uint8_t *vbuf = NULL;
        uint32_t vlen = 0;
        uint64_t bfl = 0xffffULL;
        if (!is_rm) {
            size_t vsz = (size_t)a[3];
            if (vsz > CHUNK_MAX) { free(xbuf); send_resp(req->id, 0, E2BIG, 0); return; }
            vlen = (uint32_t)vsz;
            bfl = a[4] & 3ULL;
            if (vlen > 0) {
                vbuf = malloc(vlen);
                if (!vbuf) { free(xbuf); send_resp(req->id, 0, ENOMEM, 0); return; }
                if (vm_read(req->pid, a[2], vbuf, vlen) < 0) {
                    free(xbuf); free(vbuf); send_resp(req->id, 0, EFAULT, 0); return;
                }
            }
        }
        int rc = rpc_call(76, farg, bfl, flw ? 1 : 0, xbuf, xlen, vbuf, vlen, &rep);
        free(xbuf);
        if (vbuf) free(vbuf);
        if (rc < 0) { send_resp(req->id, 0, EIO, 0); return; }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_unlink:
    case SYS_rmdir:
    case SYS_unlinkat: {
        int dfd = (req->data.nr == SYS_unlinkat) ? (int)a[0] : AT_FDCWD;
        uint64_t paddr = (req->data.nr == SYS_unlinkat) ? a[1] : a[0];
        uint64_t rmdir_fl = (req->data.nr == SYS_rmdir) ? 1 : ((req->data.nr == SYS_unlinkat && (a[2] & AT_REMOVEDIR)) ? 1 : 0);
        int derr = 0; uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, paddr, raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(14, br_dfd, rmdir_fl, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_symlink:
    case SYS_symlinkat: {
        uint64_t taddr = a[0];
        int dfd = (req->data.nr == SYS_symlink) ? AT_FDCWD : (int)a[1];
        uint64_t laddr = (req->data.nr == SYS_symlink) ? a[1] : a[2];
        int derr = 0; uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        char target[PATH_MAX], raw_link[PATH_MAX], linkp[PATH_MAX];
        int tlen = vm_read_cstr(req->pid, taddr, target, sizeof target);
        int llen = vm_read_cstr(req->pid, laddr, raw_link, sizeof raw_link);
        if (tlen < 0 || llen < 0) { send_resp(req->id, 0, tlen < 0 ? -tlen : -llen, 0); return; }
        rewrite_proc_self(req->pid, raw_link, linkp, sizeof linkp);
        if (rpc_call(15, br_dfd, 0, 0, target, (uint32_t)tlen, linkp, (uint32_t)strlen(linkp), &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_link:
    case SYS_linkat: {
        int odfd = (req->data.nr == SYS_link) ? AT_FDCWD : (int)a[0];
        uint64_t opaddr = (req->data.nr == SYS_link) ? a[0] : a[1];
        int ndfd = (req->data.nr == SYS_link) ? AT_FDCWD : (int)a[2];
        uint64_t npaddr = (req->data.nr == SYS_link) ? a[1] : a[3];
        uint64_t flw = (req->data.nr == SYS_linkat && (a[4] & AT_SYMLINK_FOLLOW)) ? 1 : 0;
        int e1 = 0, e2 = 0;
        uint64_t b1 = map_dirfd(odfd, &e1), b2 = map_dirfd(ndfd, &e2);
        if (e1 || e2) { send_resp(req->id, 0, e1 ? e1 : e2, 0); return; }
        char r1[PATH_MAX], p1[PATH_MAX], r2[PATH_MAX], p2[PATH_MAX];
        int l1 = vm_read_cstr(req->pid, opaddr, r1, sizeof r1);
        int l2 = vm_read_cstr(req->pid, npaddr, r2, sizeof r2);
        if (l1 < 0 || l2 < 0) { send_resp(req->id, 0, l1 < 0 ? -l1 : -l2, 0); return; }
        rewrite_proc_self(req->pid, r1, p1, sizeof p1);
        rewrite_proc_self(req->pid, r2, p2, sizeof p2);
        if (rpc_call(46, b1, b2, flw, p1, (uint32_t)strlen(p1), p2, (uint32_t)strlen(p2), &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_rename:
    case SYS_renameat:
    case SYS_renameat2: {
        int odfd = (req->data.nr == SYS_rename) ? AT_FDCWD : (int)a[0];
        uint64_t opaddr = (req->data.nr == SYS_rename) ? a[0] : a[1];
        int ndfd = (req->data.nr == SYS_rename) ? AT_FDCWD : (int)a[2];
        uint64_t npaddr = (req->data.nr == SYS_rename) ? a[1] : a[3];
        unsigned int rfl = (req->data.nr == SYS_renameat2) ? (unsigned int)a[4] : 0;
        int e1 = 0, e2 = 0;
        uint64_t b1 = map_dirfd(odfd, &e1), b2 = map_dirfd(ndfd, &e2);
        if (e1 || e2) { send_resp(req->id, 0, e1 ? e1 : e2, 0); return; }
        char r1[PATH_MAX], p1[PATH_MAX], r2[PATH_MAX], p2[PATH_MAX];
        int l1 = vm_read_cstr(req->pid, opaddr, r1, sizeof r1);
        int l2 = vm_read_cstr(req->pid, npaddr, r2, sizeof r2);
        if (l1 < 0 || l2 < 0) { send_resp(req->id, 0, l1 < 0 ? -l1 : -l2, 0); return; }
        rewrite_proc_self(req->pid, r1, p1, sizeof p1);
        rewrite_proc_self(req->pid, r2, p2, sizeof p2);
        uint64_t cbits = ((rfl & 1U) ? 1ULL : 0ULL) | ((rfl & 2U) ? 2ULL : 0ULL);
        uint64_t op = cbits ? 44 : 16;
        if (rpc_call(op, b1, b2, cbits, p1, (uint32_t)strlen(p1), p2, (uint32_t)strlen(p2), &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_readlink:
    case SYS_readlinkat: {
        int dfd = (req->data.nr == SYS_readlink) ? AT_FDCWD : (int)a[0];
        uint64_t paddr = (req->data.nr == SYS_readlink) ? a[0] : a[1];
        uint64_t baddr = (req->data.nr == SYS_readlink) ? a[1] : a[2];
        size_t bcap = (size_t)((req->data.nr == SYS_readlink) ? a[2] : a[3]);
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, paddr, raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        if (strcmp(raw, "/proc/self/exe") == 0 && g_orig_exe && g_orig_exe[0]) {
            size_t elen = strlen(g_orig_exe);
            if (elen > bcap) elen = bcap;
            if (elen && vm_write(req->pid, baddr, g_orig_exe, elen) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
            send_resp(req->id, (int64_t)elen, 0, 0);
            return;
        }
        int derr = 0; uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(17, br_dfd, 0, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        size_t n = rep.len < bcap ? rep.len : bcap;
        int werr = (n > 0 && vm_write(req->pid, baddr, rep.data, n) < 0) ? EFAULT : 0;
        free_reply(&rep);
        send_resp(req->id, werr ? 0 : (int64_t)n, werr, 0);
        return;
    }
    case SYS_chdir: {
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, a[0], raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(19, 0, 0, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep);
        if (e != 0) { send_resp(req->id, 0, e, 0); return; }
        /* Keep target process kernel cwd synchronized for future execve children */
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    case SYS_fchdir: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        if (rpc_call(43, (uint64_t)g_br_fd[tg], 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep);
        if (e != 0) { send_resp(req->id, 0, e, 0); return; }
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    case SYS_getcwd: {
        size_t cap = (size_t)a[1];
        if (rpc_call(20, 0, 0, 0, NULL, 0, NULL, 0, &rep) < 0) { send_resp(req->id, 0, EIO, 0); return; }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        if (rep.len + 1 > cap) { free_reply(&rep); send_resp(req->id, 0, ERANGE, 0); return; }
        uint8_t nul = 0;
        if ((rep.len && vm_write(req->pid, a[0], rep.data, rep.len) < 0) ||
            vm_write(req->pid, a[0] + rep.len, &nul, 1) < 0) {
            free_reply(&rep); send_resp(req->id, 0, EFAULT, 0); return;
        }
        int64_t rlen = (int64_t)(rep.len + 1);
        free_reply(&rep);
        send_resp(req->id, rlen, 0, 0);
        return;
    }
    case SYS_chmod:
    case SYS_fchmodat:
    case SYS_fchmodat2: {
        int dfd = (req->data.nr == SYS_chmod) ? AT_FDCWD : (int)a[0];
        uint64_t paddr = (req->data.nr == SYS_chmod) ? a[0] : a[1];
        uint64_t mode = (req->data.nr == SYS_chmod) ? a[1] : a[2];
        int derr = 0; uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, paddr, raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(37, br_dfd, mode & 07777, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_fchmod: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        if (rpc_call(36, (uint64_t)g_br_fd[tg], a[1] & 07777, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_umask: {
        if (rpc_call(38, a[0] & 0777, 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        free_reply(&rep);
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    case SYS_access:
    case SYS_faccessat:
    case SYS_faccessat2: {
        int dfd = (req->data.nr == SYS_access) ? AT_FDCWD : (int)a[0];
        uint64_t paddr = (req->data.nr == SYS_access) ? a[0] : a[1];
        uint64_t mode = (req->data.nr == SYS_access) ? a[1] : a[2];
        uint64_t fl = (req->data.nr == SYS_faccessat2) ? a[3] : 0;
        int derr = 0; uint64_t br_dfd = map_dirfd(dfd, &derr);
        if (derr) { send_resp(req->id, 0, derr, 0); return; }
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, paddr, raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(39, br_dfd, mode, (fl & AT_EACCESS) ? 1 : 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_ftruncate: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        if (rpc_call(40, (uint64_t)g_br_fd[tg], a[1], 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_truncate: {
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, a[0], raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(12, 0xffffffffffffff9cULL, O_WRONLY | O_CLOEXEC, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        int br = (int)rep.v1; free_reply(&rep);
        struct rpc_reply tr, cr;
        int e = (rpc_call(40, (uint64_t)br, a[1], 0, NULL, 0, NULL, 0, &tr) == 0) ? (int)tr.err : EIO;
        free_reply(&tr);
        if (rpc_call(5, (uint64_t)br, 0, 0, NULL, 0, NULL, 0, &cr) == 0) free_reply(&cr);
        send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_fsync:
    case SYS_fdatasync: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        if (rpc_call(41, (uint64_t)g_br_fd[tg], req->data.nr == SYS_fdatasync ? 1 : 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_utimensat: {
        int dfd = (int)a[0];
        uint64_t paddr = a[1], tsaddr = a[2];
        int fl = (int)a[3];
        uint64_t tspec[4] = { 1, 0, 1, 0 }; /* default UTIME_NOW */
        if (tsaddr != 0) {
            struct timespec ts[2];
            if (vm_read(req->pid, tsaddr, ts, sizeof ts) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
            for (int i = 0; i < 2; ++i) {
                if (ts[i].tv_nsec == UTIME_OMIT) { tspec[2*i] = 0; tspec[2*i+1] = 0; }
                else if (ts[i].tv_nsec == UTIME_NOW) { tspec[2*i] = 1; tspec[2*i+1] = 0; }
                else {
                    tspec[2*i] = 2;
                    tspec[2*i+1] = (uint64_t)ts[i].tv_sec * 1000000000ULL + (uint64_t)ts[i].tv_nsec;
                }
            }
        }
        char raw[PATH_MAX], path[PATH_MAX];
        uint64_t br_dfd = 0;
        uint64_t bbits = (fl & AT_SYMLINK_NOFOLLOW) ? 0 : 2;
        uint32_t plen_out = 0;
        if (paddr == 0) {
            if (dfd < 0 || dfd >= MAX_FDS || g_br_fd[dfd] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
            br_dfd = (uint64_t)g_br_fd[dfd];
        } else {
            int derr = 0; br_dfd = map_dirfd(dfd, &derr);
            if (derr) { send_resp(req->id, 0, derr, 0); return; }
            int plen = vm_read_cstr(req->pid, paddr, raw, sizeof raw);
            if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
            rewrite_proc_self(req->pid, raw, path, sizeof path);
            plen_out = (uint32_t)strlen(path);
            bbits |= 1;
        }
        if (rpc_call(42, br_dfd, bbits, 0, tspec, sizeof tspec, paddr ? path : NULL, plen_out, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_flock: {
        int tg = (int)a[0], op = (int)a[1];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        uint64_t bbits = ((op & LOCK_EX) ? 1ULL : 0ULL) | ((op & LOCK_UN) ? 2ULL : 0ULL) | ((op & LOCK_NB) ? 4ULL : 0ULL);
        /* Always pass LOCK_NB if blocking could stall single-threaded bridge, or direct if nonblocking */
        if (rpc_call(45, (uint64_t)g_br_fd[tg], bbits, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_statfs:
    case SYS_fstatfs: {
        if (req->data.nr == SYS_statfs) {
            char raw[PATH_MAX], path[PATH_MAX];
            int plen = vm_read_cstr(req->pid, a[0], raw, sizeof raw);
            if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
            rewrite_proc_self(req->pid, raw, path, sizeof path);
            if (rpc_call(47, 0, 0, 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
        } else {
            int tg = (int)a[0];
            if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
                send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
            }
            if (rpc_call(48, (uint64_t)g_br_fd[tg], 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
        }
        if (rep.err != 0 || rep.len < 32) {
            int e = rep.err ? (int)rep.err : EIO;
            free_reply(&rep); send_resp(req->id, 0, e, 0); return;
        }
        uint64_t ex[4]; memcpy(ex, rep.data, 32);
        struct statfs sf; memset(&sf, 0, sizeof sf);
        sf.f_type = 0xef53; /* EXT4_SUPER_MAGIC */
        sf.f_bsize = (long)rep.v1;
        sf.f_frsize = (long)rep.v1;
        sf.f_blocks = (fsblkcnt_t)rep.v2;
        sf.f_bfree = (fsblkcnt_t)ex[0];
        sf.f_bavail = (fsblkcnt_t)ex[1];
        sf.f_files = (fsfilcnt_t)ex[2];
        sf.f_ffree = (fsfilcnt_t)ex[3];
        sf.f_namelen = 255;
        free_reply(&rep);
        int werr = vm_write(req->pid, a[1], &sf, sizeof sf) < 0 ? EFAULT : 0;
        send_resp(req->id, 0, werr, 0);
        return;
    }
    case SYS_inotify_init:
    case SYS_inotify_init1: {
        int fl = (req->data.nr == SYS_inotify_init1) ? (int)a[0] : 0;
        if (rpc_call(49, (fl & IN_NONBLOCK) ? 1 : 0, 1, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0 || rep.nfds < 1) {
            int e = rep.err ? (int)rep.err : EIO;
            free_reply(&rep); send_resp(req->id, 0, e, 0); return;
        }
        int sfd = rep.fds[0]; rep.fds[0] = -1; int br = (int)rep.v1; free_reply(&rep);
        int tg = inject_fd(req->id, sfd, br, (fl & IN_CLOEXEC) != 0, false, 0, true, 0);
        if (tg < 0) send_resp(req->id, 0, -tg, 0);
        return;
    }
    case SYS_inotify_add_watch: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        char raw[PATH_MAX], path[PATH_MAX];
        int plen = vm_read_cstr(req->pid, a[1], raw, sizeof raw);
        if (plen < 0) { send_resp(req->id, 0, -plen, 0); return; }
        rewrite_proc_self(req->pid, raw, path, sizeof path);
        if (rpc_call(50, (uint64_t)g_br_fd[tg], a[2], 0, path, (uint32_t)strlen(path), NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; uint64_t wd = rep.v1; free_reply(&rep);
        send_resp(req->id, (int64_t)wd, e, 0);
        return;
    }
    case SYS_inotify_rm_watch: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) { send_resp(req->id, 0, EBADF, 0); return; }
        if (rpc_call(51, (uint64_t)g_br_fd[tg], (uint32_t)a[1], 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_ioctl: {
        int tg = (int)a[0];
        unsigned long cmd = (unsigned long)a[1];
        if (cmd == FICLONE) { send_resp(req->id, 0, EOPNOTSUPP, 0); return; }
        if (cmd == TIOCGPTPEER) { send_resp(req->id, 0, ENOSYS, 0); return; }
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        int br = g_br_fd[tg];
        if (cmd == TCGETS) {
            if (rpc_call(21, (uint64_t)br, 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
            if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
            uint64_t bits = rep.v1, vt = rep.v2;
            free_reply(&rep);
            struct termios t; memset(&t, 0, sizeof t);
            t.c_iflag = (bits & 8) ? ICRNL : 0;
            t.c_oflag = (bits & 16) ? (OPOST | ONLCR) : 0;
            t.c_cflag = B38400 | CS8 | CREAD;
            t.c_lflag = ((bits & 1) ? ICANON : 0) | ((bits & 2) ? ECHO : 0) | ((bits & 4) ? ISIG : 0);
            t.c_cc[VINTR] = 3; t.c_cc[VQUIT] = 28; t.c_cc[VERASE] = 127;
            t.c_cc[VKILL] = 21; t.c_cc[VEOF] = 4; t.c_cc[VSUSP] = 26;
            t.c_cc[VMIN] = (cc_t)(vt & 0xff);
            t.c_cc[VTIME] = (cc_t)((vt >> 8) & 0xff);
            int werr = vm_write(req->pid, a[2], &t, sizeof t) < 0 ? EFAULT : 0;
            send_resp(req->id, 0, werr, 0);
            return;
        }
        if (cmd == TCSETS || cmd == TCSETSW || cmd == TCSETSF) {
            struct termios t;
            if (vm_read(req->pid, a[2], &t, sizeof t) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
            uint64_t bits = ((t.c_lflag & ICANON) ? 1ULL : 0ULL) | ((t.c_lflag & ECHO) ? 2ULL : 0ULL) |
                            ((t.c_lflag & ISIG) ? 4ULL : 0ULL) | ((t.c_iflag & ICRNL) ? 8ULL : 0ULL) |
                            ((t.c_oflag & OPOST) ? 16ULL : 0ULL);
            uint64_t vt = (uint64_t)t.c_cc[VMIN] | ((uint64_t)t.c_cc[VTIME] << 8);
            uint64_t wh = (cmd == TCSETSW) ? 1ULL : (cmd == TCSETSF ? 2ULL : 0ULL);
            if (rpc_call(22, bits, vt, ((uint64_t)br & 0xffffULL) | (wh << 16), NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
            int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
            return;
        }
        if (cmd == TCFLSH) {
            uint64_t inQ = (a[2] == TCIFLUSH || a[2] == TCIOFLUSH) ? 1 : 0;
            uint64_t outQ = (a[2] == TCOFLUSH || a[2] == TCIOFLUSH) ? 1 : 0;
            if (rpc_call(54, (uint64_t)br, inQ, outQ, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
            int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
            return;
        }
        if (cmd == TIOCGWINSZ) {
            if (rpc_call(23, (uint64_t)br, 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
            if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
            struct winsize ws = { .ws_row = (unsigned short)rep.v1, .ws_col = (unsigned short)rep.v2, 0, 0 };
            free_reply(&rep);
            int werr = vm_write(req->pid, a[2], &ws, sizeof ws) < 0 ? EFAULT : 0;
            send_resp(req->id, 0, werr, 0);
            return;
        }
        if (cmd == TIOCSWINSZ) {
            struct winsize ws;
            if (vm_read(req->pid, a[2], &ws, sizeof ws) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
            if (rpc_call(24, (uint64_t)br, ws.ws_row, ws.ws_col, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
            int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
            return;
        }
        if (cmd == FIONBIO) {
            int on = 0;
            if (vm_read(req->pid, a[2], &on, sizeof on) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
            if (rpc_call(7, (uint64_t)br, on ? 1 : 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, 0, EIO, 0); return;
            }
            int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
            return;
        }
        if (cmd == FIOCLEX || cmd == FIONCLEX) {
            if (rpc_call(8, (uint64_t)br, cmd == FIOCLEX ? 1 : 0, 0, NULL, 0, NULL, 0, &rep) == 0)
                free_reply(&rep);
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        bridge_log("IOCTL_PASSTHROUGH fd=%d cmd=0x%lx\n", tg, cmd);
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
    case SYS_poll:
    case SYS_ppoll: {
        nfds_t nfds = (nfds_t)a[1];
        if (nfds > 4096) { send_resp(req->id, 0, EINVAL, 0); return; }
        struct pollfd *ufds = calloc(nfds ? nfds : 1, sizeof *ufds);
        if (!ufds) { send_resp(req->id, 0, ENOMEM, 0); return; }
        if (nfds > 0 && vm_read(req->pid, a[0], ufds, nfds * sizeof *ufds) < 0) {
            free(ufds); send_resp(req->id, 0, EFAULT, 0); return;
        }
        int64_t tmo = -1;
        if (req->data.nr == SYS_poll) {
            tmo = (int)a[2];
        } else if (a[2] != 0) {
            struct timespec ts;
            if (vm_read(req->pid, a[2], &ts, sizeof ts) < 0) {
                free(ufds); send_resp(req->id, 0, EFAULT, 0); return;
            }
            tmo = ts.tv_sec * 1000 + (ts.tv_nsec + 999999) / 1000000;
        }
        handle_poll_common(req, ufds, nfds, tmo, from_park);
        return;
    }
    case SYS_select:
    case SYS_pselect6: {
        int maxfd = (int)a[0];
        if (maxfd < 0 || maxfd > 1024) { send_resp(req->id, 0, EINVAL, 0); return; }
        size_t set_bytes = (size_t)((maxfd + 63) / 64) * 8;
        uint8_t rset[128] = {0}, wset[128] = {0}, eset[128] = {0};
        if (a[1] && vm_read(req->pid, a[1], rset, set_bytes) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        if (a[2] && vm_read(req->pid, a[2], wset, set_bytes) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        if (a[3] && vm_read(req->pid, a[3], eset, set_bytes) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        struct pollfd *ufds = calloc((size_t)(maxfd ? maxfd : 1), sizeof *ufds);
        if (!ufds) { send_resp(req->id, 0, ENOMEM, 0); return; }
        nfds_t nfds = 0;
        for (int fd = 0; fd < maxfd; ++fd) {
            short ev = 0;
            if (rset[fd / 8] & (1U << (fd % 8))) ev |= POLLIN;
            if (wset[fd / 8] & (1U << (fd % 8))) ev |= POLLOUT;
            if (eset[fd / 8] & (1U << (fd % 8))) ev |= POLLPRI;
            if (ev) { ufds[nfds].fd = fd; ufds[nfds].events = ev; nfds++; }
        }
        int64_t tmo = -1;
        if (req->data.nr == SYS_select && a[4] != 0) {
            struct timeval tv;
            if (vm_read(req->pid, a[4], &tv, sizeof tv) < 0) { free(ufds); send_resp(req->id, 0, EFAULT, 0); return; }
            tmo = tv.tv_sec * 1000 + (tv.tv_usec + 999) / 1000;
        } else if (req->data.nr == SYS_pselect6 && a[4] != 0) {
            struct timespec ts;
            if (vm_read(req->pid, a[4], &ts, sizeof ts) < 0) { free(ufds); send_resp(req->id, 0, EFAULT, 0); return; }
            tmo = ts.tv_sec * 1000 + (ts.tv_nsec + 999999) / 1000000;
        }
        handle_poll_common(req, ufds, nfds, tmo, from_park);
        return;
    }
    case SYS_socket: {
        int dom = (int)a[0], ty = (int)a[1], proto = (int)a[2];
        int base_ty = ty & ~(SOCK_NONBLOCK | SOCK_CLOEXEC);
        uint64_t dom_code = 0;
        if (dom == AF_INET) dom_code = 0;
        else if (dom == AF_INET6) dom_code = 1;
        else if (dom == AF_UNIX) dom_code = 2;
        else {
            bridge_log("SOCKET_PASSTHROUGH dom=%d ty=0x%x proto=%d\n", dom, ty, proto);
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        uint64_t pr_code = 0;
        bool ok_pr = false;
        if (base_ty == SOCK_STREAM && (proto == 0 || (dom != AF_UNIX && proto == IPPROTO_TCP))) {
            pr_code = 0; ok_pr = true;
        } else if (base_ty == SOCK_DGRAM) {
            if ((dom == AF_INET && proto == IPPROTO_ICMP) || (dom == AF_INET6 && proto == IPPROTO_ICMPV6)) {
                pr_code = 3; ok_pr = true;
            } else if (proto == 0 || (dom != AF_UNIX && proto == IPPROTO_UDP)) {
                pr_code = 1; ok_pr = true;
            }
        } else if (base_ty == SOCK_RAW) {
            if ((dom == AF_INET && proto == IPPROTO_ICMP) || (dom == AF_INET6 && proto == IPPROTO_ICMPV6)) {
                pr_code = 2; ok_pr = true;
            }
        }
        if (!ok_pr) {
            bridge_log("SOCKET_PASSTHROUGH dom=%d ty=0x%x proto=%d\n", dom, ty, proto);
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        uint64_t cbits = ((ty & SOCK_NONBLOCK) ? 1ULL : 0ULL) | 2ULL;
        if (rpc_call(78, dom_code, pr_code, cbits, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0 || rep.nfds < 1) {
            int e = rep.err ? (int)rep.err : EIO;
            free_reply(&rep); send_resp(req->id, 0, e, 0); return;
        }
        int sfd = rep.fds[0]; rep.fds[0] = -1; int br = (int)rep.v1; free_reply(&rep);
        int tg = inject_fd(req->id, sfd, br, (ty & SOCK_CLOEXEC) != 0, false, 0, true, 0);
        if (tg < 0) send_resp(req->id, 0, -tg, 0);
        return;
    }
    case SYS_socketpair: {
        int dom = (int)a[0], ty = (int)a[1];
        int base_ty = ty & ~(SOCK_NONBLOCK | SOCK_CLOEXEC);
        if (dom != AF_UNIX || (base_ty != SOCK_STREAM && base_ty != SOCK_DGRAM)) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
            return;
        }
        if (rpc_call(62, base_ty == SOCK_DGRAM ? 1 : 0, (ty & SOCK_NONBLOCK) ? 1 : 0, 1, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0 || rep.nfds < 2) {
            int e = rep.err ? (int)rep.err : EIO;
            free_reply(&rep); send_resp(req->id, 0, e, 0); return;
        }
        int s0 = rep.fds[0], s1 = rep.fds[1]; rep.fds[0] = rep.fds[1] = -1;
        int b0 = (int)rep.v1, b1 = (int)rep.v2; free_reply(&rep);
        int t0 = inject_fd(req->id, s0, b0, (ty & SOCK_CLOEXEC) != 0, false, 0, false, 0);
        if (t0 < 0) {
            struct rpc_reply cr; if (rpc_call(5, (uint64_t)b1, 0, 0, NULL, 0, NULL, 0, &cr) == 0) free_reply(&cr);
            close(s1); send_resp(req->id, 0, -t0, 0); return;
        }
        int t1 = inject_fd(req->id, s1, b1, (ty & SOCK_CLOEXEC) != 0, false, 0, false, 0);
        if (t1 < 0) { drop_tg_slot(t0); send_resp(req->id, 0, -t1, 0); return; }
        int pair[2] = { t0, t1 };
        if (vm_write(req->pid, a[3], pair, sizeof pair) < 0) {
            drop_tg_slot(t0); drop_tg_slot(t1);
            send_resp(req->id, 0, EFAULT, 0); return;
        }
        send_resp(req->id, 0, 0, 0);
        return;
    }
    case SYS_bind:
    case SYS_connect: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        uint64_t kind = 0, port = 0; char upath[128]; uint32_t ulen = 0;
        int perr = parse_sockaddr_in(req->pid, a[1], (uint32_t)a[2], &kind, &port, upath, &ulen);
        if (perr < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        uint64_t op = (req->data.nr == SYS_bind) ? 63 : 66;
        if (rpc_call(op, (uint64_t)g_br_fd[tg], kind, port, upath, ulen, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_listen: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        if (rpc_call(64, (uint64_t)g_br_fd[tg], a[1], 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_accept:
    case SYS_accept4: {
        int tg = (int)a[0];
        int fl = (req->data.nr == SYS_accept4) ? (int)a[3] : 0;
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        if (!from_park && would_block_now(tg, POLLIN)) {
            if (park_request(req, PARK_IO, g_sup_fd[tg], POLLIN, 0)) return;
        }
        if (rpc_call(65, (uint64_t)g_br_fd[tg], (fl & SOCK_NONBLOCK) ? 1 : 0, 1, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0 || rep.nfds < 1) {
            int e = rep.err ? (int)rep.err : EIO;
            free_reply(&rep); send_resp(req->id, 0, e, 0); return;
        }
        int sfd = rep.fds[0]; rep.fds[0] = -1; int br = (int)rep.v1; free_reply(&rep);
        if (a[1] != 0 && a[2] != 0) {
            struct rpc_reply pr;
            if (rpc_call(67, (uint64_t)br, 1, 0, NULL, 0, NULL, 0, &pr) == 0 && pr.err == 0)
                (void)write_sockaddr_out(req->pid, a[1], a[2], pr.v1, pr.v2, pr.data, pr.len);
            free_reply(&pr);
        }
        int ctg = inject_fd(req->id, sfd, br, (fl & SOCK_CLOEXEC) != 0, false, 0, true, 0);
        if (ctg < 0) send_resp(req->id, 0, -ctg, 0);
        return;
    }
    case SYS_getsockname:
    case SYS_getpeername: {
        int tg = (int)a[0];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        if (rpc_call(67, (uint64_t)g_br_fd[tg], req->data.nr == SYS_getpeername ? 1 : 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        int werr = write_sockaddr_out(req->pid, a[1], a[2], rep.v1, rep.v2, rep.data, rep.len);
        free_reply(&rep);
        send_resp(req->id, 0, werr < 0 ? -werr : 0, 0);
        return;
    }
    case SYS_getsockopt: {
        int tg = (int)a[0], lvl = (int)a[1], opt = (int)a[2];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0 || lvl != SOL_SOCKET || opt != SO_ERROR) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        socklen_t olen = 0;
        if (a[4] == 0 || vm_read(req->pid, a[4], &olen, sizeof olen) < 0) {
            send_resp(req->id, 0, EFAULT, 0); return;
        }
        if (rpc_call(79, (uint64_t)g_br_fd[tg], 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        int errval = (int)rep.v1;
        free_reply(&rep);
        socklen_t to_copy = olen < (socklen_t)sizeof errval ? olen : (socklen_t)sizeof errval;
        if (to_copy && a[3] != 0 && vm_write(req->pid, a[3], &errval, to_copy) < 0) {
            send_resp(req->id, 0, EFAULT, 0); return;
        }
        if (vm_write(req->pid, a[4], &to_copy, sizeof to_copy) < 0) {
            send_resp(req->id, 0, EFAULT, 0); return;
        }
        send_resp(req->id, 0, 0, 0);
        return;
    }
    case SYS_setsockopt: {
        int tg = (int)a[0], lvl = (int)a[1], opt = (int)a[2];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        uint64_t code = 0;
        if (lvl == IPPROTO_TCP && opt == TCP_NODELAY) code = 1;
        else if (lvl == SOL_SOCKET && opt == SO_REUSEADDR) code = 2;
        else if (lvl == SOL_SOCKET && opt == SO_KEEPALIVE) code = 3;
        if (code == 0 || a[4] < 4) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        int val = 0;
        if (vm_read(req->pid, a[3], &val, 4) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        if (rpc_call(68, (uint64_t)g_br_fd[tg], code, val ? 1 : 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_shutdown: {
        int tg = (int)a[0], how = (int)a[1];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        uint64_t rd = (how == SHUT_RD || how == SHUT_RDWR) ? 1 : 0;
        uint64_t wr = (how == SHUT_WR || how == SHUT_RDWR) ? 1 : 0;
        if (rpc_call(28, (uint64_t)g_br_fd[tg], rd, wr, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_sendto: {
        int tg = (int)a[0], fl = (int)a[3];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0 || (fl & ~(MSG_NOSIGNAL | MSG_DONTWAIT)) != 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        if (a[4] == 0) {
            do_stream_rw(req, true, false, tg, a[1], (size_t)a[2], 0, from_park);
            return;
        }
        uint64_t kind = 0, port = 0; char upath[128]; uint32_t ulen = 0;
        if (parse_sockaddr_in(req->pid, a[4], (uint32_t)a[5], &kind, &port, upath, &ulen) < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        size_t len = (size_t)a[2] > CHUNK_MAX ? CHUNK_MAX : (size_t)a[2];
        uint8_t *buf = malloc(len ? len : 1);
        if (!buf) { send_resp(req->id, 0, ENOMEM, 0); return; }
        if (len && vm_read(req->pid, a[1], buf, len) < 0) { free(buf); send_resp(req->id, 0, EFAULT, 0); return; }
        if (rpc_call(69, (uint64_t)g_br_fd[tg], kind + 1, port, buf, (uint32_t)len, upath, ulen, &rep) < 0) {
            free(buf); send_resp(req->id, 0, EIO, 0); return;
        }
        free(buf);
        int e = (int)rep.err; uint64_t n = rep.v1; free_reply(&rep);
        send_resp(req->id, (int64_t)n, e, 0);
        return;
    }
    case SYS_recvfrom: {
        int tg = (int)a[0], fl = (int)a[3];
        if (tg < 0 || tg >= MAX_FDS || g_br_fd[tg] < 0 || (fl & ~MSG_DONTWAIT) != 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        if (a[4] == 0 && !(fl & MSG_DONTWAIT)) {
            do_stream_rw(req, false, false, tg, a[1], (size_t)a[2], 0, from_park);
            return;
        }
        if (fl & MSG_DONTWAIT) {
            int sfd = g_sup_fd[tg];
            if (sfd >= 0) {
                struct pollfd pfd = { .fd = sfd, .events = POLLIN, .revents = 0 };
                if (poll(&pfd, 1, 0) <= 0) { send_resp(req->id, 0, EAGAIN, 0); return; }
            }
        } else if (!from_park && would_block_now(tg, POLLIN)) {
            if (park_request(req, PARK_IO, g_sup_fd[tg], POLLIN, 0)) return;
        }
        size_t cap = (size_t)a[2] > CHUNK_MAX ? CHUNK_MAX : (size_t)a[2];
        if (rpc_call(70, (uint64_t)g_br_fd[tg], cap, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        size_t pay_len = (size_t)rep.v1;
        if (pay_len > rep.len) pay_len = rep.len;
        if (pay_len > 0 && vm_write(req->pid, a[1], rep.data, pay_len) < 0) {
            free_reply(&rep); send_resp(req->id, 0, EFAULT, 0); return;
        }
        int werr = 0;
        if (a[4] != 0 && a[5] != 0) {
            if (rep.v2 != 0) {
                uint64_t kind = (rep.v2 & 0xffULL) - 1ULL;
                uint64_t port = (rep.v2 >> 8) & 0xffffffULL;
                uint32_t rlen = (uint32_t)(rep.v2 >> 32);
                const uint8_t *rdata = (pay_len + rlen <= rep.len) ? (rep.data + pay_len) : NULL;
                werr = write_sockaddr_out(req->pid, a[4], a[5], kind, port, rdata, rdata ? rlen : 0);
            } else {
                socklen_t zero = 0;
                if (vm_write(req->pid, a[5], &zero, sizeof zero) < 0) werr = -EFAULT;
            }
        }
        free_reply(&rep);
        if (werr < 0) send_resp(req->id, 0, -werr, 0);
        else send_resp(req->id, (int64_t)pay_len, 0, 0);
        return;
    }
    case SYS_copy_file_range:
    case SYS_sendfile: {
        bool is_cfr = (req->data.nr == SYS_copy_file_range);
        int infd = is_cfr ? (int)a[0] : (int)a[1];
        int outfd = is_cfr ? (int)a[2] : (int)a[0];
        uint64_t in_off_ptr = is_cfr ? a[1] : a[2];
        uint64_t out_off_ptr = is_cfr ? a[3] : 0;
        size_t len = is_cfr ? (size_t)a[4] : (size_t)a[3];
        if (infd < 0 || infd >= MAX_FDS || g_br_fd[infd] < 0 ||
            outfd < 0 || outfd >= MAX_FDS || g_br_fd[outfd] < 0) {
            send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return;
        }
        int64_t in_off = 0, out_off = 0;
        if (in_off_ptr && vm_read(req->pid, in_off_ptr, &in_off, 8) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        if (out_off_ptr && vm_read(req->pid, out_off_ptr, &out_off, 8) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        size_t total = 0;
        int err = 0;
        while (total < len) {
            size_t chunk = len - total > CHUNK_MAX ? CHUNK_MAX : len - total;
            struct rpc_reply rr, wr;
            if (rpc_call(in_off_ptr ? 2 : 0, (uint64_t)g_br_fd[infd], chunk, (uint64_t)in_off, NULL, 0, NULL, 0, &rr) < 0) {
                err = EIO; break;
            }
            if (rr.err != 0) { err = (int)rr.err; free_reply(&rr); break; }
            if (rr.len == 0) { free_reply(&rr); break; }
            if (rpc_call(out_off_ptr ? 3 : 1, (uint64_t)g_br_fd[outfd], 0, (uint64_t)out_off, rr.data, rr.len, NULL, 0, &wr) < 0) {
                free_reply(&rr); err = EIO; break;
            }
            uint32_t got = rr.len;
            free_reply(&rr);
            if (wr.err != 0) { err = (int)wr.err; free_reply(&wr); break; }
            size_t wrote = (size_t)wr.v1;
            free_reply(&wr);
            total += wrote;
            if (in_off_ptr) in_off += (int64_t)wrote;
            if (out_off_ptr) out_off += (int64_t)wrote;
            if (wrote < got) break;
        }
        if (total > 0) {
            if (in_off_ptr) (void)vm_write(req->pid, in_off_ptr, &in_off, 8);
            if (out_off_ptr) (void)vm_write(req->pid, out_off_ptr, &out_off, 8);
            send_resp(req->id, (int64_t)total, 0, 0);
        } else {
            send_resp(req->id, 0, err, 0);
        }
        return;
    }
    case SYS_clock_gettime: {
        clockid_t cid = (clockid_t)a[0];
        uint64_t op = (cid == CLOCK_REALTIME || cid == CLOCK_REALTIME_COARSE) ? 71 :
                      ((cid == CLOCK_MONOTONIC || cid == CLOCK_MONOTONIC_RAW ||
                        cid == CLOCK_MONOTONIC_COARSE || cid == CLOCK_BOOTTIME) ? 29 : 0);
        if (op == 0) { send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return; }
        if (rpc_call(op, 0, 0, 0, NULL, 0, NULL, 0, &rep) < 0) { send_resp(req->id, 0, EIO, 0); return; }
        if (rep.err != 0) { int e = (int)rep.err; free_reply(&rep); send_resp(req->id, 0, e, 0); return; }
        struct timespec ts = { .tv_sec = (time_t)(rep.v1 / 1000000000ULL), .tv_nsec = (long)(rep.v1 % 1000000000ULL) };
        free_reply(&rep);
        int werr = vm_write(req->pid, a[1], &ts, sizeof ts) < 0 ? EFAULT : 0;
        send_resp(req->id, 0, werr, 0);
        return;
    }
    case SYS_gettimeofday: {
        if (rpc_call(71, 0, 0, 0, NULL, 0, NULL, 0, &rep) < 0) { send_resp(req->id, 0, EIO, 0); return; }
        uint64_t ns = rep.v1; free_reply(&rep);
        if (a[0]) {
            struct timeval tv = { .tv_sec = (time_t)(ns / 1000000000ULL), .tv_usec = (suseconds_t)((ns / 1000ULL) % 1000000ULL) };
            if (vm_write(req->pid, a[0], &tv, sizeof tv) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        }
        send_resp(req->id, 0, 0, 0);
        return;
    }
    case SYS_time: {
        if (rpc_call(71, 0, 0, 0, NULL, 0, NULL, 0, &rep) < 0) { send_resp(req->id, 0, EIO, 0); return; }
        time_t sec = (time_t)(rep.v1 / 1000000000ULL); free_reply(&rep);
        if (a[0] && vm_write(req->pid, a[0], &sec, sizeof sec) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        send_resp(req->id, (int64_t)sec, 0, 0);
        return;
    }
    case SYS_nanosleep:
    case SYS_clock_nanosleep: {
        uint64_t ts_addr = (req->data.nr == SYS_nanosleep) ? a[0] : a[2];
        int fl = (req->data.nr == SYS_clock_nanosleep) ? (int)a[1] : 0;
        if (fl & TIMER_ABSTIME) { send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE); return; }
        struct timespec ts;
        if (vm_read(req->pid, ts_addr, &ts, sizeof ts) < 0) { send_resp(req->id, 0, EFAULT, 0); return; }
        uint64_t ns = (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
        if (!from_park && ns > 2000000ULL) {
            if (park_request(req, PARK_SLEEP, -1, 0, mono_ns_now() + ns)) return;
        }
        if (rpc_call(30, from_park ? 0 : ns, 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
            send_resp(req->id, 0, EIO, 0); return;
        }
        int e = (int)rep.err; free_reply(&rep);
        send_resp(req->id, 0, e, 0);
        return;
    }
    case SYS_getrandom: {
        size_t want = (size_t)a[1];
        size_t total = 0;
        while (total < want) {
            size_t chunk = want - total > CHUNK_MAX ? CHUNK_MAX : want - total;
            if (rpc_call(72, chunk, 0, 0, NULL, 0, NULL, 0, &rep) < 0) {
                send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : EIO, 0); return;
            }
            if (rep.err != 0 || rep.len == 0) {
                int e = rep.err ? (int)rep.err : EIO;
                free_reply(&rep);
                send_resp(req->id, total ? (int64_t)total : 0, total ? 0 : e, 0); return;
            }
            if (vm_write(req->pid, a[0] + total, rep.data, rep.len) < 0) {
                free_reply(&rep); send_resp(req->id, 0, EFAULT, 0); return;
            }
            total += rep.len;
            free_reply(&rep);
        }
        send_resp(req->id, (int64_t)total, 0, 0);
        return;
    }
    case SYS_uname: {
        if (rpc_call(57, 0, 0, 0, NULL, 0, NULL, 0, &rep) < 0) { send_resp(req->id, 0, EIO, 0); return; }
        free_reply(&rep);
        struct utsname uts; memset(&uts, 0, sizeof uts);
        (void)uname(&uts);
        int werr = vm_write(req->pid, a[0], &uts, sizeof uts) < 0 ? EFAULT : 0;
        send_resp(req->id, 0, werr, 0);
        return;
    }
    default:
        send_resp(req->id, 0, 0, SECCOMP_USER_NOTIF_FLAG_CONTINUE);
        return;
    }
}

static int send_fd_once(int sock, int fd) {
    char c = 'N';
    struct iovec iov = { &c, 1 };
    char cbuf[CMSG_SPACE(sizeof(int))];
    memset(cbuf, 0, sizeof cbuf);
    struct msghdr msg = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = cbuf, .msg_controllen = sizeof cbuf };
    struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
    cm->cmsg_level = SOL_SOCKET; cm->cmsg_type = SCM_RIGHTS; cm->cmsg_len = CMSG_LEN(sizeof(int));
    memcpy(CMSG_DATA(cm), &fd, sizeof(int));
    return sendmsg(sock, &msg, 0) < 0 ? -1 : 0;
}

static int recv_fd_once(int sock) {
    char c;
    struct iovec iov = { &c, 1 };
    char cbuf[CMSG_SPACE(sizeof(int))];
    struct msghdr msg = { .msg_iov = &iov, .msg_iovlen = 1, .msg_control = cbuf, .msg_controllen = sizeof cbuf };
    if (recvmsg(sock, &msg, MSG_CMSG_CLOEXEC) <= 0) return -1;
    struct cmsghdr *cm = CMSG_FIRSTHDR(&msg);
    if (!cm) return -1;
    int fd = -1;
    memcpy(&fd, CMSG_DATA(cm), sizeof(int));
    return fd;
}

static int install_seccomp_listener(void) {
    static const uint32_t syscalls[] = {
        SYS_read, SYS_write, SYS_open, SYS_close, SYS_stat, SYS_fstat, SYS_lstat, SYS_poll,
        SYS_lseek, SYS_ioctl, SYS_pread64, SYS_pwrite64, SYS_readv, SYS_writev, SYS_access,
        SYS_pipe, SYS_select, SYS_dup, SYS_dup2, SYS_nanosleep, SYS_sendfile, SYS_socket,
        SYS_connect, SYS_accept, SYS_sendto, SYS_recvfrom, SYS_shutdown, SYS_bind, SYS_listen,
        SYS_getsockname, SYS_getpeername, SYS_socketpair, SYS_setsockopt, SYS_fcntl, SYS_flock,
        SYS_fsync, SYS_fdatasync, SYS_truncate, SYS_ftruncate, SYS_getcwd, SYS_chdir, SYS_fchdir,
        SYS_rename, SYS_mkdir, SYS_rmdir, SYS_creat, SYS_link, SYS_unlink, SYS_symlink,
        SYS_readlink, SYS_chmod, SYS_fchmod, SYS_umask, SYS_gettimeofday, SYS_statfs, SYS_fstatfs,
        SYS_time, SYS_clock_gettime, SYS_clock_nanosleep, SYS_inotify_init, SYS_inotify_add_watch,
        SYS_inotify_rm_watch, SYS_openat, SYS_mkdirat, SYS_newfstatat, SYS_unlinkat, SYS_renameat,
        SYS_linkat, SYS_symlinkat, SYS_readlinkat, SYS_fchmodat, SYS_faccessat, SYS_pselect6,
        SYS_ppoll, SYS_utimensat, SYS_accept4, SYS_dup3, SYS_pipe2, SYS_inotify_init1,
        SYS_preadv, SYS_pwritev, SYS_renameat2, SYS_getrandom, SYS_copy_file_range,
        SYS_preadv2, SYS_pwritev2, SYS_statx, SYS_close_range, SYS_openat2, SYS_faccessat2,
        SYS_getdents64, SYS_uname, SYS_getsockopt, SYS_mknod, SYS_mknodat,
        SYS_setxattr, SYS_lsetxattr, SYS_fsetxattr, SYS_getxattr, SYS_lgetxattr, SYS_fgetxattr,
        SYS_listxattr, SYS_llistxattr, SYS_flistxattr, SYS_removexattr, SYS_lremovexattr, SYS_fremovexattr
    };
    const size_t nsys = sizeof(syscalls) / sizeof(syscalls[0]);
    struct sock_filter *ins = calloc(nsys + 16, sizeof *ins);
    if (!ins) return -1;
    size_t k = 0;
    /* Check x86_64 arch */
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, arch));
    ins[k++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, AUDIT_ARCH_X86_64, 1, 0);
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);
    /* Load syscall nr */
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr));
    /* Fast-path SYS_mmap: allow if MAP_ANONYMOUS (0x20) in args[3] lo32, else USER_NOTIF */
    ins[k++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_mmap, 0, 4);
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, args[3]));
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_ALU | BPF_AND | BPF_K, MAP_ANONYMOUS);
    ins[k++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, 0, 0, 1);
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_USER_NOTIF);
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);

    size_t notif_idx = k + nsys + 1;
    for (size_t i = 0; i < nsys; ++i) {
        uint8_t jt = (uint8_t)(notif_idx - (k + 1));
        ins[k++] = (struct sock_filter)BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, syscalls[i], jt, 0);
    }
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW);
    ins[k++] = (struct sock_filter)BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_USER_NOTIF);

    struct sock_fprog prog = { .len = (unsigned short)k, .filter = ins };
    int nfd = (int)syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_NEW_LISTENER, &prog);
    free(ins);
    return nfd;
}

int main(int argc, char **argv, char **envp) {
    (void)argc;
    const char *target_bin = getenv("LOJITA_TARGET_BIN");
    if (!target_bin || !target_bin[0]) target_bin = "/opt/ref_executable";
    const char *bridge_bin = getenv("LOJITA_BRIDGE_BIN");
    if (!bridge_bin || !bridge_bin[0]) bridge_bin = "/opt/lojita-backend-bridge";
    const char *orig_env = getenv("LOJITA_ORIG_EXE");
    if (orig_env && orig_env[0]) g_orig_exe = orig_env;
    const char *ro_env = getenv("LOJITA_ALLOW_RO_MMAP");
    if (ro_env && ro_env[0] == '1') g_allow_ro_mmap = true;
    const char *log_path = getenv("LOJITA_BRIDGE_LOG");
    if (log_path && log_path[0]) g_log = fopen(log_path, "a");

    for (int i = 0; i < MAX_FDS; ++i) { g_br_fd[i] = -1; g_sup_fd[i] = -1; }
    int log_fd = g_log ? fileno(g_log) : -1;

    /* Snapshot inherited open fds before creating supervisor sockets */
    int init_fds[128], n_init = 0;
    DIR * dp = opendir("/proc/self/fd");
    if (dp) {
        int dfd = dirfd(dp);
        struct dirent *de;
        while ((de = readdir(dp)) != NULL && n_init < 128) {
            if (de->d_name[0] < '0' || de->d_name[0] > '9') continue;
            int f = 0;
            for (const char *s = de->d_name; *s >= '0' && *s <= '9'; ++s) f = f * 10 + (*s - '0');
            if (f == dfd || f == log_fd || f == 199 || f >= MAX_FDS) continue;
            int fdfl = fcntl(f, F_GETFD);
            if (fdfl < 0 || (fdfl & FD_CLOEXEC)) continue;
            init_fds[n_init++] = f;
        }
        closedir(dp);
    } else {
        init_fds[0] = 0; init_fds[1] = 1; init_fds[2] = 2; n_init = 3;
    }

    int rpc_sv[2], hs_sv[2];
    if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, rpc_sv) < 0 ||
        socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, hs_sv) < 0) {
        perror("socketpair"); return 126;
    }

    pid_t sup_pid = getpid();
    /* Spawn lojita-backend-bridge (PosixMachine CoreCaps) */
    g_bridge_pid = fork();
    if (g_bridge_pid < 0) { perror("fork bridge"); return 126; }
    if (g_bridge_pid == 0) {
        (void)prctl(PR_SET_PDEATHSIG, SIGKILL, 0, 0, 0);
        if (getppid() != sup_pid) _exit(127);
        signal(SIGINT, SIG_IGN);
        signal(SIGTERM, SIG_IGN);
        signal(SIGQUIT, SIG_IGN);
        signal(SIGHUP, SIG_IGN);
        signal(SIGTSTP, SIG_IGN);
        if (dup2(rpc_sv[1], 199) < 0) _exit(127);
        char * const bargv[] = { (char *)bridge_bin, NULL };
        execve(bridge_bin, bargv, envp);
        _exit(127);
    }
    close(rpc_sv[1]);
    g_rpc_fd = rpc_sv[0];

    /* Duplicate supervisor poll handles for inherited fds >= 1000? Use F_DUPFD_CLOEXEC >= 512 */
    for (int i = 0; i < n_init; ++i) {
        int f = init_fds[i];
        int sfd = fcntl(f, F_DUPFD_CLOEXEC, 512);
        g_br_fd[f] = f;
        g_sup_fd[f] = sfd;
        g_is_reg[f] = probe_is_reg_fd(sfd >= 0 ? sfd : f);
    }

    /* Spawn target binary under seccomp_unotify */
    g_target_pid = fork();
    if (g_target_pid < 0) { perror("fork target"); return 126; }
    if (g_target_pid == 0) {
        (void)prctl(PR_SET_PDEATHSIG, SIGKILL, 0, 0, 0);
        if (getppid() != sup_pid) _exit(127);
        (void)prctl(PR_SET_PTRACER, PR_SET_PTRACER_ANY, 0, 0, 0);
        (void)prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0);
        int nfd = install_seccomp_listener();
        if (nfd < 0 || send_fd_once(hs_sv[1], nfd) < 0) _exit(126);
        close(nfd);
        close(hs_sv[1]);
        execve(target_bin, argv, envp);
        _exit(127);
    }
    close(hs_sv[1]);
    /* Close target's inherited fds in supervisor so only g_sup_fd + g_br_fd remain */
    for (int i = 0; i < n_init; ++i) {
        int f = init_fds[i];
        if (f != log_fd) close(f);
    }

    g_notif_fd = recv_fd_once(hs_sv[0]);
    close(hs_sv[0]);
    if (g_notif_fd < 0) {
        int st = 0; waitpid(g_target_pid, &st, 0);
        return 126;
    }
    (void)fcntl(g_notif_fd, F_SETFL, O_NONBLOCK);

    static const int fwd_sigs[] = { SIGINT, SIGTERM, SIGHUP, SIGQUIT, SIGWINCH, SIGUSR1, SIGUSR2 };
    for (size_t i = 0; i < sizeof(fwd_sigs)/sizeof(fwd_sigs[0]); ++i) {
        struct sigaction sa;
        memset(&sa, 0, sizeof sa);
        sa.sa_handler = forward_sig_handler;
        sigemptyset(&sa.sa_mask);
        sa.sa_flags = SA_RESTART;
        (void)sigaction(fwd_sigs[i], &sa, NULL);
    }

    int target_status = 0;
    bool target_reaped = false;

    while (!target_reaped) {
        pid_t w = waitpid(g_target_pid, &target_status, WNOHANG);
        if (w == g_target_pid) { target_reaped = true; break; }

        struct pollfd pfds[1 + MAX_PARKED];
        int pmap[1 + MAX_PARKED];
        nfds_t np = 0;
        pfds[np].fd = g_notif_fd;
        pfds[np].events = POLLIN;
        pfds[np].revents = 0;
        np++;

        uint64_t now = mono_ns_now();
        int timeout_ms = 25;
        for (int i = 0; i < MAX_PARKED; ++i) {
            if (!g_parked[i].active) continue;
            if (!notif_valid(g_parked[i].req.id)) {
                g_parked[i].active = false;
                continue;
            }
            if (g_parked[i].kind == PARK_SLEEP || g_parked[i].kind == PARK_POLL) {
                if (now >= g_parked[i].deadline_ns) { timeout_ms = 0; }
                else {
                    uint64_t rem_ms = (g_parked[i].deadline_ns - now) / 1000000ULL;
                    if ((int)rem_ms < timeout_ms) timeout_ms = (int)rem_ms;
                }
            }
            if (g_parked[i].sup_fd >= 0) {
                pfds[np].fd = g_parked[i].sup_fd;
                pfds[np].events = g_parked[i].events;
                pfds[np].revents = 0;
                pmap[np] = i;
                np++;
            } else if (g_parked[i].kind == PARK_POLL && timeout_ms > 5) {
                timeout_ms = 5;
            }
        }

        (void)poll(pfds, np, timeout_ms);
        now = mono_ns_now();

        /* Drain all pending seccomp notifications first */
        while (1) {
            struct pollfd npfd = { .fd = g_notif_fd, .events = POLLIN, .revents = 0 };
            if (poll(&npfd, 1, 0) <= 0 || !(npfd.revents & POLLIN)) break;
            struct seccomp_notif req;
            memset(&req, 0, sizeof req);
            if (ioctl(g_notif_fd, SECCOMP_IOCTL_NOTIF_RECV, &req) < 0) {
                if (errno == EINTR) continue;
                break;
            }
            handle_notif(&req, false);
        }

        /* Resume ready or expired parked requests */
        for (nfds_t j = 1; j < np; ++j) {
            int idx = pmap[j];
            if (!g_parked[idx].active) continue;
            if (pfds[j].revents != 0) {
                struct seccomp_notif copy = g_parked[idx].req;
                g_parked[idx].active = false;
                if (notif_valid(copy.id)) handle_notif(&copy, true);
            }
        }
        for (int i = 0; i < MAX_PARKED; ++i) {
            if (!g_parked[i].active) continue;
            if (!notif_valid(g_parked[i].req.id)) { g_parked[i].active = false; continue; }
            if ((g_parked[i].kind == PARK_SLEEP && now >= g_parked[i].deadline_ns) ||
                (g_parked[i].kind == PARK_POLL && (now >= g_parked[i].deadline_ns || g_parked[i].sup_fd < 0))) {
                struct seccomp_notif copy = g_parked[i].req;
                bool expired = (now >= g_parked[i].deadline_ns);
                uint64_t saved_dl = g_parked[i].deadline_ns;
                enum park_kind pk = g_parked[i].kind;
                g_parked[i].active = false;
                if (pk == PARK_POLL && !expired) {
                    g_repark_deadline = saved_dl;
                    handle_notif(&copy, false);
                    g_repark_deadline = 0;
                } else {
                    handle_notif(&copy, true);
                }
            }
        }
    }

    /* Shut down lojita-backend-bridge cleanly */
    struct rpc_reply bye;
    if (rpc_call(99, 0, 0, 0, NULL, 0, NULL, 0, &bye) == 0) free_reply(&bye);
    close(g_rpc_fd);
    close(g_notif_fd);
    (void)waitpid(g_bridge_pid, NULL, 0);
    if (g_log) fclose(g_log);

    if (WIFEXITED(target_status)) return WEXITSTATUS(target_status);
    if (WIFSIGNALED(target_status)) return 128 + WTERMSIG(target_status);
    return 1;
}
