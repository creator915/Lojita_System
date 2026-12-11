#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/B3sum"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Types.olean" -c "$B/c/B3sum_Types.c" "src/B3sum/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Types.c" -o "$B/o/B3sum_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Platform.olean" -c "$B/c/B3sum_Platform.c" "src/B3sum/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Platform.c" -o "$B/o/B3sum_Platform.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Driver.olean" -c "$B/c/B3sum_Driver.c" "src/B3sum/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Driver.c" -o "$B/o/B3sum_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Render.olean" -c "$B/c/B3sum_Render.c" "src/B3sum/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Render.c" -o "$B/o/B3sum_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Cli.olean" -c "$B/c/B3sum_Cli.c" "src/B3sum/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Cli.c" -o "$B/o/B3sum_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Parallel.olean" -c "$B/c/B3sum_Parallel.c" "src/B3sum/Parallel.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Parallel.c" -o "$B/o/B3sum_Parallel.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Digest.olean" -c "$B/c/B3sum_Digest.c" "src/B3sum/Digest.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Digest.c" -o "$B/o/B3sum_Digest.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/CheckLine.olean" -c "$B/c/B3sum_CheckLine.c" "src/B3sum/CheckLine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_CheckLine.c" -o "$B/o/B3sum_CheckLine.o"
"$TC/bin/lean" -R src -o "$B/lean/B3sum/Main.olean" -c "$B/c/B3sum_Main.c" "src/B3sum/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/B3sum_Main.c" -o "$B/o/B3sum_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/B3sum_Types.o" \
  "$B/o/B3sum_Platform.o" \
  "$B/o/B3sum_Driver.o" \
  "$B/o/B3sum_Render.o" \
  "$B/o/B3sum_Cli.o" \
  "$B/o/B3sum_Parallel.o" \
  "$B/o/B3sum_Digest.o" \
  "$B/o/B3sum_CheckLine.o" \
  "$B/o/B3sum_Main.o" \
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
