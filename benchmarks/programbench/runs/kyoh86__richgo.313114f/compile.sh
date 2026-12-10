#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Richgo"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Types.olean" -c "$B/c/Richgo_Types.c" "src/Richgo/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Types.c" -o "$B/o/Richgo_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Stream.olean" -c "$B/c/Richgo_Stream.c" "src/Richgo/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Stream.c" -o "$B/o/Richgo_Stream.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Format.olean" -c "$B/c/Richgo_Format.c" "src/Richgo/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Format.c" -o "$B/o/Richgo_Format.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/UnicodeData.olean" -c "$B/c/Richgo_UnicodeData.c" "src/Richgo/UnicodeData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_UnicodeData.c" -o "$B/o/Richgo_UnicodeData.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Unicode.olean" -c "$B/c/Richgo_Unicode.c" "src/Richgo/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Unicode.c" -o "$B/o/Richgo_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Process.olean" -c "$B/c/Richgo_Process.c" "src/Richgo/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Process.c" -o "$B/o/Richgo_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Cli.olean" -c "$B/c/Richgo_Cli.c" "src/Richgo/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Cli.c" -o "$B/o/Richgo_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Regex.olean" -c "$B/c/Richgo_Regex.c" "src/Richgo/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Regex.c" -o "$B/o/Richgo_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Command.olean" -c "$B/c/Richgo_Command.c" "src/Richgo/Command.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Command.c" -o "$B/o/Richgo_Command.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Config.olean" -c "$B/c/Richgo_Config.c" "src/Richgo/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Config.c" -o "$B/o/Richgo_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Theme.olean" -c "$B/c/Richgo_Theme.c" "src/Richgo/Theme.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Theme.c" -o "$B/o/Richgo_Theme.o"
"$TC/bin/lean" -R src -o "$B/lean/Richgo/Main.olean" -c "$B/c/Richgo_Main.c" "src/Richgo/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Richgo_Main.c" -o "$B/o/Richgo_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Richgo_Types.o" \
  "$B/o/Richgo_Stream.o" \
  "$B/o/Richgo_Format.o" \
  "$B/o/Richgo_UnicodeData.o" \
  "$B/o/Richgo_Unicode.o" \
  "$B/o/Richgo_Process.o" \
  "$B/o/Richgo_Cli.o" \
  "$B/o/Richgo_Regex.o" \
  "$B/o/Richgo_Command.o" \
  "$B/o/Richgo_Config.o" \
  "$B/o/Richgo_Theme.o" \
  "$B/o/Richgo_Main.o" \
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
