#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Minimap"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Types.olean" -c "$B/c/Minimap_Types.c" "src/Minimap/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Types.c" -o "$B/o/Minimap_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Decode.olean" -c "$B/c/Minimap_Decode.c" "src/Minimap/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Decode.c" -o "$B/o/Minimap_Decode.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Rows.olean" -c "$B/c/Minimap_Rows.c" "src/Minimap/Rows.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Rows.c" -o "$B/o/Minimap_Rows.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Raster.olean" -c "$B/c/Minimap_Raster.c" "src/Minimap/Raster.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Raster.c" -o "$B/o/Minimap_Raster.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Completions.olean" -c "$B/c/Minimap_Completions.c" "src/Minimap/Completions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Completions.c" -o "$B/o/Minimap_Completions.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Driver.olean" -c "$B/c/Minimap_Driver.c" "src/Minimap/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Driver.c" -o "$B/o/Minimap_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Numbers.olean" -c "$B/c/Minimap_Numbers.c" "src/Minimap/Numbers.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Numbers.c" -o "$B/o/Minimap_Numbers.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Display.olean" -c "$B/c/Minimap_Display.c" "src/Minimap/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Display.c" -o "$B/o/Minimap_Display.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Cli.olean" -c "$B/c/Minimap_Cli.c" "src/Minimap/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Cli.c" -o "$B/o/Minimap_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Minimap/Main.olean" -c "$B/c/Minimap_Main.c" "src/Minimap/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Minimap_Main.c" -o "$B/o/Minimap_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Minimap_Types.o" \
  "$B/o/Minimap_Decode.o" \
  "$B/o/Minimap_Rows.o" \
  "$B/o/Minimap_Raster.o" \
  "$B/o/Minimap_Completions.o" \
  "$B/o/Minimap_Driver.o" \
  "$B/o/Minimap_Numbers.o" \
  "$B/o/Minimap_Display.o" \
  "$B/o/Minimap_Cli.o" \
  "$B/o/Minimap_Main.o" \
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
