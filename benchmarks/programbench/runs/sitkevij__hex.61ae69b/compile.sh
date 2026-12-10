#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Hx"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Types.olean" -c "$B/c/Hx_Types.c" "src/Hx/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Types.c" -o "$B/o/Hx_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Port.olean" -c "$B/c/Hx_Port.c" "src/Hx/Port.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Port.c" -o "$B/o/Hx_Port.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Wave.olean" -c "$B/c/Hx_Wave.c" "src/Hx/Wave.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Wave.c" -o "$B/o/Hx_Wave.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Stream.olean" -c "$B/c/Hx_Stream.c" "src/Hx/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Stream.c" -o "$B/o/Hx_Stream.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Dump.olean" -c "$B/c/Hx_Dump.c" "src/Hx/Dump.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Dump.c" -o "$B/o/Hx_Dump.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/CliText.olean" -c "$B/c/Hx_CliText.c" "src/Hx/CliText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_CliText.c" -o "$B/o/Hx_CliText.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Cli.olean" -c "$B/c/Hx_Cli.c" "src/Hx/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Cli.c" -o "$B/o/Hx_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Arrays.olean" -c "$B/c/Hx_Arrays.c" "src/Hx/Arrays.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Arrays.c" -o "$B/o/Hx_Arrays.o"
"$TC/bin/lean" -R src -o "$B/lean/Hx/Main.olean" -c "$B/c/Hx_Main.c" "src/Hx/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hx_Main.c" -o "$B/o/Hx_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Hx_Types.o" \
  "$B/o/Hx_Port.o" \
  "$B/o/Hx_Wave.o" \
  "$B/o/Hx_Stream.o" \
  "$B/o/Hx_Dump.o" \
  "$B/o/Hx_CliText.o" \
  "$B/o/Hx_Cli.o" \
  "$B/o/Hx_Arrays.o" \
  "$B/o/Hx_Main.o" \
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
