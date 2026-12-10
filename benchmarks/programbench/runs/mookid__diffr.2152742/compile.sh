#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Diffr"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Types.olean" -c "$B/c/Diffr_Types.c" "src/Diffr/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Types.c" -o "$B/o/Diffr_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Cli.olean" -c "$B/c/Diffr_Cli.c" "src/Diffr/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Cli.c" -o "$B/o/Diffr_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Colors.olean" -c "$B/c/Diffr_Colors.c" "src/Diffr/Colors.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Colors.c" -o "$B/o/Diffr_Colors.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Unicode.olean" -c "$B/c/Diffr_Unicode.c" "src/Diffr/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Unicode.c" -o "$B/o/Diffr_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Tokens.olean" -c "$B/c/Diffr_Tokens.c" "src/Diffr/Tokens.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Tokens.c" -o "$B/o/Diffr_Tokens.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Refine.olean" -c "$B/c/Diffr_Refine.c" "src/Diffr/Refine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Refine.c" -o "$B/o/Diffr_Refine.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Numbers.olean" -c "$B/c/Diffr_Numbers.c" "src/Diffr/Numbers.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Numbers.c" -o "$B/o/Diffr_Numbers.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Filter.olean" -c "$B/c/Diffr_Filter.c" "src/Diffr/Filter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Filter.c" -o "$B/o/Diffr_Filter.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Metrics.olean" -c "$B/c/Diffr_Metrics.c" "src/Diffr/Metrics.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Metrics.c" -o "$B/o/Diffr_Metrics.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Driver.olean" -c "$B/c/Diffr_Driver.c" "src/Diffr/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Driver.c" -o "$B/o/Diffr_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Common.olean" -c "$B/c/Diffr_Common.c" "src/Diffr/Common.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Common.c" -o "$B/o/Diffr_Common.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Projection.olean" -c "$B/c/Diffr_Projection.c" "src/Diffr/Projection.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Projection.c" -o "$B/o/Diffr_Projection.o"
"$TC/bin/lean" -R src -o "$B/lean/Diffr/Main.olean" -c "$B/c/Diffr_Main.c" "src/Diffr/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Diffr_Main.c" -o "$B/o/Diffr_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Diffr_Types.o" \
  "$B/o/Diffr_Cli.o" \
  "$B/o/Diffr_Colors.o" \
  "$B/o/Diffr_Unicode.o" \
  "$B/o/Diffr_Tokens.o" \
  "$B/o/Diffr_Refine.o" \
  "$B/o/Diffr_Numbers.o" \
  "$B/o/Diffr_Filter.o" \
  "$B/o/Diffr_Metrics.o" \
  "$B/o/Diffr_Driver.o" \
  "$B/o/Diffr_Common.o" \
  "$B/o/Diffr_Projection.o" \
  "$B/o/Diffr_Main.o" \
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
