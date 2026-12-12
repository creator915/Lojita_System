#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Caesium"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Types.olean" -c "$B/c/Caesium_Types.c" "src/Caesium/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Types.c" -o "$B/o/Caesium_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Zlib.olean" -c "$B/c/Caesium_Zlib.c" "src/Caesium/Zlib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Zlib.c" -o "$B/o/Caesium_Zlib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/PngRead.olean" -c "$B/c/Caesium_PngRead.c" "src/Caesium/PngRead.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_PngRead.c" -o "$B/o/Caesium_PngRead.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/PngWrite.olean" -c "$B/c/Caesium_PngWrite.c" "src/Caesium/PngWrite.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_PngWrite.c" -o "$B/o/Caesium_PngWrite.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Photo.olean" -c "$B/c/Caesium_Photo.c" "src/Caesium/Photo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Photo.c" -o "$B/o/Caesium_Photo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Jpeg.olean" -c "$B/c/Caesium_Jpeg.c" "src/Caesium/Jpeg.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Jpeg.c" -o "$B/o/Caesium_Jpeg.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Report.olean" -c "$B/c/Caesium_Report.c" "src/Caesium/Report.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Report.c" -o "$B/o/Caesium_Report.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Files.olean" -c "$B/c/Caesium_Files.c" "src/Caesium/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Files.c" -o "$B/o/Caesium_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Cli.olean" -c "$B/c/Caesium_Cli.c" "src/Caesium/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Cli.c" -o "$B/o/Caesium_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Resize.olean" -c "$B/c/Caesium_Resize.c" "src/Caesium/Resize.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Resize.c" -o "$B/o/Caesium_Resize.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Runner.olean" -c "$B/c/Caesium_Runner.c" "src/Caesium/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Runner.c" -o "$B/o/Caesium_Runner.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Gif.olean" -c "$B/c/Caesium_Gif.c" "src/Caesium/Gif.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Gif.c" -o "$B/o/Caesium_Gif.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Webp.olean" -c "$B/c/Caesium_Webp.c" "src/Caesium/Webp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Webp.c" -o "$B/o/Caesium_Webp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Caesium/Main.olean" -c "$B/c/Caesium_Main.c" "src/Caesium/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caesium_Main.c" -o "$B/o/Caesium_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Caesium_Types.o" \
  "$B/o/Caesium_Zlib.o" \
  "$B/o/Caesium_PngRead.o" \
  "$B/o/Caesium_PngWrite.o" \
  "$B/o/Caesium_Photo.o" \
  "$B/o/Caesium_Jpeg.o" \
  "$B/o/Caesium_Report.o" \
  "$B/o/Caesium_Files.o" \
  "$B/o/Caesium_Cli.o" \
  "$B/o/Caesium_Resize.o" \
  "$B/o/Caesium_Runner.o" \
  "$B/o/Caesium_Gif.o" \
  "$B/o/Caesium_Webp.o" \
  "$B/o/Caesium_Main.o" \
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
