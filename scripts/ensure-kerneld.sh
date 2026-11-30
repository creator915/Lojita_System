#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd -- "$(dirname -- "$0")/.." && pwd)"
cd "$ROOT"

export PATH="$HOME/.elan/bin:$PATH"
RELEASE="$(lean --print-prefix)"
export LEAN_SYSROOT="$RELEASE"
export PATH="$RELEASE/bin:$PATH"
export LC_ALL=C.UTF-8 LANG=C.UTF-8

SOCK="${LOJITA_KERNELD_SOCK:-$ROOT/.lojita/kerneld.sock}"
CAS="${LOJITA_KERNELD_CAS:-$ROOT/.lojita/cas}"
LOG="$ROOT/.lojita/kerneld.log"
DAEMON="$ROOT/.lake/build/bin/lojita-kerneld"
CLI="$ROOT/.lake/build/bin/lojita-kernel-cli"

mkdir -p "$ROOT/.lojita" "$CAS"

if [[ ! -x "$DAEMON" || ! -x "$CLI" ]]; then
  lake build LojitaCtx:static Lojita:static lojita-kerneld lojita-kernel-cli
fi

if [[ -S "$SOCK" ]] && "$CLI" ping --sock "$SOCK" >/dev/null 2>&1; then
  exit 0
fi

setsid nohup "$DAEMON" "$SOCK" "$CAS" "$ROOT/.lake/build/lib/lean" >>"$LOG" 2>&1 </dev/null &

for _ in $(seq 1 120); do
  if [[ -S "$SOCK" ]] && "$CLI" ping --sock "$SOCK" >/dev/null 2>&1; then
    exit 0
  fi
  sleep 0.1
done

echo "ERROR: lojita-kerneld failed to become ready on $SOCK" >&2
tail -n 50 "$LOG" >&2 || true
exit 1
