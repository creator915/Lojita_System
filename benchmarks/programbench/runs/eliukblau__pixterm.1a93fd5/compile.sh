#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Pix"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Types.olean" -c "$B/c/Pix_Types.c" "src/Pix/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Types.c" -o "$B/o/Pix_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Bitmap.olean" -c "$B/c/Pix_Bitmap.c" "src/Pix/Bitmap.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Bitmap.c" -o "$B/o/Pix_Bitmap.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Jpeg.olean" -c "$B/c/Pix_Jpeg.c" "src/Pix/Jpeg.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Jpeg.c" -o "$B/o/Pix_Jpeg.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Cli.olean" -c "$B/c/Pix_Cli.c" "src/Pix/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Cli.c" -o "$B/o/Pix_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Inflate.olean" -c "$B/c/Pix_Inflate.c" "src/Pix/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Inflate.c" -o "$B/o/Pix_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Http.olean" -c "$B/c/Pix_Http.c" "src/Pix/Http.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Http.c" -o "$B/o/Pix_Http.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Fetch.olean" -c "$B/c/Pix_Fetch.c" "src/Pix/Fetch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Fetch.c" -o "$B/o/Pix_Fetch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Tiff.olean" -c "$B/c/Pix_Tiff.c" "src/Pix/Tiff.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Tiff.c" -o "$B/o/Pix_Tiff.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Scale.olean" -c "$B/c/Pix_Scale.c" "src/Pix/Scale.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Scale.c" -o "$B/o/Pix_Scale.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Render.olean" -c "$B/c/Pix_Render.c" "src/Pix/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Render.c" -o "$B/o/Pix_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Png.olean" -c "$B/c/Pix_Png.c" "src/Pix/Png.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Png.c" -o "$B/o/Pix_Png.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Time.olean" -c "$B/c/Pix_Time.c" "src/Pix/Time.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Time.c" -o "$B/o/Pix_Time.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Webp.olean" -c "$B/c/Pix_Webp.c" "src/Pix/Webp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Webp.c" -o "$B/o/Pix_Webp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pix/Main.olean" -c "$B/c/Pix_Main.c" "src/Pix/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pix_Main.c" -o "$B/o/Pix_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Pix_Types.o" \
  "$B/o/Pix_Bitmap.o" \
  "$B/o/Pix_Jpeg.o" \
  "$B/o/Pix_Cli.o" \
  "$B/o/Pix_Inflate.o" \
  "$B/o/Pix_Http.o" \
  "$B/o/Pix_Fetch.o" \
  "$B/o/Pix_Tiff.o" \
  "$B/o/Pix_Scale.o" \
  "$B/o/Pix_Render.o" \
  "$B/o/Pix_Png.o" \
  "$B/o/Pix_Time.o" \
  "$B/o/Pix_Webp.o" \
  "$B/o/Pix_Main.o" \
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
