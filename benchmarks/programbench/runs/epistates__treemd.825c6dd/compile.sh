#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Tmd"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Types.olean" -c "$B/c/Tmd_Types.c" "src/Tmd/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Types.c" -o "$B/o/Tmd_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Runtime.olean" -c "$B/c/Tmd_Runtime.c" "src/Tmd/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Runtime.c" -o "$B/o/Tmd_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Preferences.olean" -c "$B/c/Tmd_Preferences.c" "src/Tmd/Preferences.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Preferences.c" -o "$B/o/Tmd_Preferences.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/HelpText.olean" -c "$B/c/Tmd_HelpText.c" "src/Tmd/HelpText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_HelpText.c" -o "$B/o/Tmd_HelpText.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/CliStyle.olean" -c "$B/c/Tmd_CliStyle.c" "src/Tmd/CliStyle.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_CliStyle.c" -o "$B/o/Tmd_CliStyle.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Args.olean" -c "$B/c/Tmd_Args.c" "src/Tmd/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Args.c" -o "$B/o/Tmd_Args.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Completions.olean" -c "$B/c/Tmd_Completions.c" "src/Tmd/Completions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Completions.c" -o "$B/o/Tmd_Completions.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Driver.olean" -c "$B/c/Tmd_Driver.c" "src/Tmd/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Driver.c" -o "$B/o/Tmd_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Numbers.olean" -c "$B/c/Tmd_Numbers.c" "src/Tmd/Numbers.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Numbers.c" -o "$B/o/Tmd_Numbers.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Syntax.olean" -c "$B/c/Tmd_Syntax.c" "src/Tmd/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Syntax.c" -o "$B/o/Tmd_Syntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Query.olean" -c "$B/c/Tmd_Query.c" "src/Tmd/Query.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Query.c" -o "$B/o/Tmd_Query.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Unicode.olean" -c "$B/c/Tmd_Unicode.c" "src/Tmd/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Unicode.c" -o "$B/o/Tmd_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/ScreenInk.olean" -c "$B/c/Tmd_ScreenInk.c" "src/Tmd/ScreenInk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_ScreenInk.c" -o "$B/o/Tmd_ScreenInk.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Graphics.olean" -c "$B/c/Tmd_Graphics.c" "src/Tmd/Graphics.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Graphics.c" -o "$B/o/Tmd_Graphics.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Png.olean" -c "$B/c/Tmd_Png.c" "src/Tmd/Png.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Png.c" -o "$B/o/Tmd_Png.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Tui.olean" -c "$B/c/Tmd_Tui.c" "src/Tmd/Tui.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Tui.c" -o "$B/o/Tmd_Tui.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Blocks.olean" -c "$B/c/Tmd_Blocks.c" "src/Tmd/Blocks.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Blocks.c" -o "$B/o/Tmd_Blocks.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Head.olean" -c "$B/c/Tmd_Head.c" "src/Tmd/Head.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Head.c" -o "$B/o/Tmd_Head.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Links.olean" -c "$B/c/Tmd_Links.c" "src/Tmd/Links.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Links.c" -o "$B/o/Tmd_Links.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/QSelect.olean" -c "$B/c/Tmd_QSelect.c" "src/Tmd/QSelect.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_QSelect.c" -o "$B/o/Tmd_QSelect.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/QFuncs.olean" -c "$B/c/Tmd_QFuncs.c" "src/Tmd/QFuncs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_QFuncs.c" -o "$B/o/Tmd_QFuncs.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Picture.olean" -c "$B/c/Tmd_Picture.c" "src/Tmd/Picture.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Picture.c" -o "$B/o/Tmd_Picture.o"
"$TC/bin/lean" -R src -o "$B/lean/Tmd/Main.olean" -c "$B/c/Tmd_Main.c" "src/Tmd/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tmd_Main.c" -o "$B/o/Tmd_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Tmd_Types.o" \
  "$B/o/Tmd_Runtime.o" \
  "$B/o/Tmd_Preferences.o" \
  "$B/o/Tmd_HelpText.o" \
  "$B/o/Tmd_CliStyle.o" \
  "$B/o/Tmd_Args.o" \
  "$B/o/Tmd_Completions.o" \
  "$B/o/Tmd_Driver.o" \
  "$B/o/Tmd_Numbers.o" \
  "$B/o/Tmd_Syntax.o" \
  "$B/o/Tmd_Query.o" \
  "$B/o/Tmd_Unicode.o" \
  "$B/o/Tmd_ScreenInk.o" \
  "$B/o/Tmd_Graphics.o" \
  "$B/o/Tmd_Png.o" \
  "$B/o/Tmd_Tui.o" \
  "$B/o/Tmd_Blocks.o" \
  "$B/o/Tmd_Head.o" \
  "$B/o/Tmd_Links.o" \
  "$B/o/Tmd_QSelect.o" \
  "$B/o/Tmd_QFuncs.o" \
  "$B/o/Tmd_Picture.o" \
  "$B/o/Tmd_Main.o" \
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
