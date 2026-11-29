#ifndef LOJITA_POSIX_HOST_H
#define LOJITA_POSIX_HOST_H

#include <lean/lean.h>
#include <stdint.h>

extern const char *lojita_saved_argv0;

LEAN_EXPORT lean_obj_res lojita_posix_call(uint32_t operation, uint64_t a,
    uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y);

lean_obj_res lojita_posix_ext_call(uint32_t operation, uint64_t a,
    uint64_t b, uint64_t c, b_lean_obj_arg x, b_lean_obj_arg y);

#endif
