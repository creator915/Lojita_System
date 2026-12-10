#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$ROOT"

export PATH="$HOME/.elan/bin:$PATH"
RELEASE="$(lean --print-prefix)"
export LEAN_SYSROOT="$RELEASE"
export PATH="$RELEASE/bin:$PATH"
export LC_ALL=C.UTF-8 LANG=C.UTF-8

BUILD_DIR="$ROOT/.lojita/kerneld-next-build"
BIN="$ROOT/.lojita/lojita-kerneld-next"
SOCK="$ROOT/.lojita/kerneld.sock"
PID_FILE="$ROOT/.lojita/kerneld.pid"
CAS="$ROOT/.lojita/cas"
LOG="$ROOT/.lojita/kerneld-next.log"
CLI="$ROOT/.lake/build/bin/lojita-kernel-cli"

export LOJITA_MAX_MEM_MB="${LOJITA_MAX_MEM_MB:-32768}"
export LOJITA_CACHE_CAP="${LOJITA_CACHE_CAP:-512}"
export LOJITA_PRELOAD_MATHLIB="${LOJITA_PRELOAD_MATHLIB:-1}"

mkdir -p "$BUILD_DIR/LojitaDaemonNext" "$ROOT/.lojita" "$CAS"

LAKE_LP="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$BUILD_DIR:$LAKE_LP"

MODS=(
  ExtCount
  KernelLimitsNext
  KernelGuardNext
  SyntaxTriageNext
  ElabGuardNext
  CompileGuardNext
  DriverNext
  ServerDaemonNext
  Main
)

echo "=== Compiling LojitaDaemonNext/* (original files untouched; maxMem=${LOJITA_MAX_MEM_MB}MB cap=${LOJITA_CACHE_CAP} mathlib=${LOJITA_PRELOAD_MATHLIB}) ==="
for name in "${MODS[@]}"; do
  lean -R "$ROOT" \
    -o "$BUILD_DIR/LojitaDaemonNext/${name}.olean" \
    -c "$BUILD_DIR/${name}.c" \
    "LojitaDaemonNext/${name}.lean"
done

echo "=== Linking .lojita/lojita-kerneld-next ==="
CFLAGS=(-O2 -I "$RELEASE/include" -ffp-contract=off -fPIC)
OBJS=()
for name in "${MODS[@]}"; do
  cc "${CFLAGS[@]}" -c "$BUILD_DIR/${name}.c" -o "$BUILD_DIR/${name}.o"
  OBJS+=("$BUILD_DIR/${name}.o")
done

leanc -o "$BIN" \
  "${OBJS[@]}" \
  -L "$ROOT/.lake/build/lib" \
  -L "$ROOT/.lake/build/lib/lean" \
  -Wl,--start-group \
  -llojita_Lojita -llojita_LojitaCtx -lposix_host -leval_guard -ltree_cas \
  -Wl,--end-group \
  -lcrypto -rdynamic

echo "=== Stopping old workspace lojita-kerneld (this workspace only) ==="
if [[ -f "$PID_FILE" ]]; then
  OLD_PID="$(cat "$PID_FILE" || true)"
  if [[ -n "$OLD_PID" ]] && kill -0 "$OLD_PID" 2>/dev/null; then
    kill "$OLD_PID" || true
    for _ in $(seq 1 30); do
      kill -0 "$OLD_PID" 2>/dev/null || break
      sleep 0.1
    done
    kill -9 "$OLD_PID" 2>/dev/null || true
  fi
fi
rm -f "$SOCK"

echo "=== Starting .lojita/lojita-kerneld-next ==="
setsid nohup "$BIN" "$SOCK" "$CAS" "$ROOT/.lake/build/lib/lean" >>"$LOG" 2>&1 </dev/null &

for _ in $(seq 1 900); do
  if [[ -S "$SOCK" ]] && "$CLI" ping --sock "$SOCK" >/dev/null 2>&1; then
    PID_NOW="$(cat "$PID_FILE")"
    echo "READY: lojita-kerneld-next pid=$PID_NOW"
    ps -o pid,rss,vsz,cmd -p "$PID_NOW"
    "$CLI" ping --sock "$SOCK"
    exit 0
  fi
  sleep 0.2
done

echo "ERROR: lojita-kerneld-next failed to start" >&2
tail -n 50 "$LOG" >&2 || true
exit 1
