#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Stk"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Types.olean" -c "$B/c/Stk_Types.c" "src/Stk/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Types.c" -o "$B/o/Stk_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Transform.olean" -c "$B/c/Stk_Transform.c" "src/Stk/Transform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Transform.c" -o "$B/o/Stk_Transform.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Reads.olean" -c "$B/c/Stk_Reads.c" "src/Stk/Reads.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Reads.c" -o "$B/o/Stk_Reads.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Cli.olean" -c "$B/c/Stk_Cli.c" "src/Stk/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Cli.c" -o "$B/o/Stk_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Runtime.olean" -c "$B/c/Stk_Runtime.c" "src/Stk/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Runtime.c" -o "$B/o/Stk_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Misc.olean" -c "$B/c/Stk_Misc.c" "src/Stk/Misc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Misc.c" -o "$B/o/Stk_Misc.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Signals.olean" -c "$B/c/Stk_Signals.c" "src/Stk/Signals.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Signals.c" -o "$B/o/Stk_Signals.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Gzip.olean" -c "$B/c/Stk_Gzip.c" "src/Stk/Gzip.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Gzip.c" -o "$B/o/Stk_Gzip.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Regions.olean" -c "$B/c/Stk_Regions.c" "src/Stk/Regions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Regions.c" -o "$B/o/Stk_Regions.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Stats.olean" -c "$B/c/Stk_Stats.c" "src/Stk/Stats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Stats.c" -o "$B/o/Stk_Stats.o"
"$TC/bin/lean" -R src -o "$B/lean/Stk/Main.olean" -c "$B/c/Stk_Main.c" "src/Stk/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Stk_Main.c" -o "$B/o/Stk_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Stk_Types.o" \
  "$B/o/Stk_Transform.o" \
  "$B/o/Stk_Reads.o" \
  "$B/o/Stk_Cli.o" \
  "$B/o/Stk_Runtime.o" \
  "$B/o/Stk_Misc.o" \
  "$B/o/Stk_Signals.o" \
  "$B/o/Stk_Gzip.o" \
  "$B/o/Stk_Regions.o" \
  "$B/o/Stk_Stats.o" \
  "$B/o/Stk_Main.o" \
  "$B/o/Main.o" \
  -L"$SDK/lib" -L"$TC/lib/lean" -L"$TC/lib" \
  -Wl,--start-group \
  -llojita__sdk_Ownership -llojita__sdk_LojitaRuntime -llojita__sdk_LojitaCtx -lposix_host \
  -lStd -lInit -lleanrt -lcadical \
  -lc++ -lc++abi -lunwind -lgmp -luv \
  -lpthread -ldl -lrt -lm -lc \
  -Wl,--end-group -Wl,--gc-sections \
  -o ./executable
rm -rf "$B"
