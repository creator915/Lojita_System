#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Hexyl"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Types.olean" -c "$B/c/Hexyl_Types.c" "src/Hexyl/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Types.c" -o "$B/o/Hexyl_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Count.olean" -c "$B/c/Hexyl_Count.c" "src/Hexyl/Count.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Count.c" -o "$B/o/Hexyl_Count.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Pigments.olean" -c "$B/c/Hexyl_Pigments.c" "src/Hexyl/Pigments.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Pigments.c" -o "$B/o/Hexyl_Pigments.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Layout.olean" -c "$B/c/Hexyl_Layout.c" "src/Hexyl/Layout.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Layout.c" -o "$B/o/Hexyl_Layout.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Settings.olean" -c "$B/c/Hexyl_Settings.c" "src/Hexyl/Settings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Settings.c" -o "$B/o/Hexyl_Settings.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Stream.olean" -c "$B/c/Hexyl_Stream.c" "src/Hexyl/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Stream.c" -o "$B/o/Hexyl_Stream.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Texts.olean" -c "$B/c/Hexyl_Texts.c" "src/Hexyl/Texts.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Texts.c" -o "$B/o/Hexyl_Texts.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Runtime.olean" -c "$B/c/Hexyl_Runtime.c" "src/Hexyl/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Runtime.c" -o "$B/o/Hexyl_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Driver.olean" -c "$B/c/Hexyl_Driver.c" "src/Hexyl/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Driver.c" -o "$B/o/Hexyl_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Cli.olean" -c "$B/c/Hexyl_Cli.c" "src/Hexyl/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Cli.c" -o "$B/o/Hexyl_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Hexyl/Main.olean" -c "$B/c/Hexyl_Main.c" "src/Hexyl/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hexyl_Main.c" -o "$B/o/Hexyl_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Hexyl_Types.o" \
  "$B/o/Hexyl_Count.o" \
  "$B/o/Hexyl_Pigments.o" \
  "$B/o/Hexyl_Layout.o" \
  "$B/o/Hexyl_Settings.o" \
  "$B/o/Hexyl_Stream.o" \
  "$B/o/Hexyl_Texts.o" \
  "$B/o/Hexyl_Runtime.o" \
  "$B/o/Hexyl_Driver.o" \
  "$B/o/Hexyl_Cli.o" \
  "$B/o/Hexyl_Main.o" \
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
