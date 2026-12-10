#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Style"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Style/Types.olean" -c "$B/c/Style_Types.c" "src/Style/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Types.c" -o "$B/o/Style_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/Cli.olean" -c "$B/c/Style_Cli.c" "src/Style/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Cli.c" -o "$B/o/Style_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/Platform.olean" -c "$B/c/Style_Platform.c" "src/Style/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Platform.c" -o "$B/o/Style_Platform.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/Effects.olean" -c "$B/c/Style_Effects.c" "src/Style/Effects.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Effects.c" -o "$B/o/Style_Effects.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/ThemeFile.olean" -c "$B/c/Style_ThemeFile.c" "src/Style/ThemeFile.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_ThemeFile.c" -o "$B/o/Style_ThemeFile.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/Catalog.olean" -c "$B/c/Style_Catalog.c" "src/Style/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Catalog.c" -o "$B/o/Style_Catalog.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/Application.olean" -c "$B/c/Style_Application.c" "src/Style/Application.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Application.c" -o "$B/o/Style_Application.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/Config.olean" -c "$B/c/Style_Config.c" "src/Style/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Config.c" -o "$B/o/Style_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Style/Main.olean" -c "$B/c/Style_Main.c" "src/Style/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Style_Main.c" -o "$B/o/Style_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Style_Types.o" \
  "$B/o/Style_Cli.o" \
  "$B/o/Style_Platform.o" \
  "$B/o/Style_Effects.o" \
  "$B/o/Style_ThemeFile.o" \
  "$B/o/Style_Catalog.o" \
  "$B/o/Style_Application.o" \
  "$B/o/Style_Config.o" \
  "$B/o/Style_Main.o" \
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
