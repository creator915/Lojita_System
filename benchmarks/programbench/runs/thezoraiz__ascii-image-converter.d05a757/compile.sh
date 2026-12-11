#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Art"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Base.olean" -c "$B/c/Art_Base.c" "src/Art/Base.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Base.c" -o "$B/o/Art_Base.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Font.olean" -c "$B/c/Art_Font.c" "src/Art/Font.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Font.c" -o "$B/o/Art_Font.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Vp.olean" -c "$B/c/Art_Vp.c" "src/Art/Vp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Vp.c" -o "$B/o/Art_Vp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Cli.olean" -c "$B/c/Art_Cli.c" "src/Art/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Cli.c" -o "$B/o/Art_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Stream.olean" -c "$B/c/Art_Stream.c" "src/Art/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Stream.c" -o "$B/o/Art_Stream.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Jpeg.olean" -c "$B/c/Art_Jpeg.c" "src/Art/Jpeg.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Jpeg.c" -o "$B/o/Art_Jpeg.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Png.olean" -c "$B/c/Art_Png.c" "src/Art/Png.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Png.c" -o "$B/o/Art_Png.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Gif.olean" -c "$B/c/Art_Gif.c" "src/Art/Gif.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Gif.c" -o "$B/o/Art_Gif.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Bmp.olean" -c "$B/c/Art_Bmp.c" "src/Art/Bmp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Bmp.c" -o "$B/o/Art_Bmp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Webp.olean" -c "$B/c/Art_Webp.c" "src/Art/Webp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Webp.c" -o "$B/o/Art_Webp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Decode.olean" -c "$B/c/Art_Decode.c" "src/Art/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Decode.c" -o "$B/o/Art_Decode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Render.olean" -c "$B/c/Art_Render.c" "src/Art/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Render.c" -o "$B/o/Art_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Paint.olean" -c "$B/c/Art_Paint.c" "src/Art/Paint.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Paint.c" -o "$B/o/Art_Paint.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Art/Main.olean" -c "$B/c/Art_Main.c" "src/Art/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Art_Main.c" -o "$B/o/Art_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Art_Base.o" \
  "$B/o/Art_Font.o" \
  "$B/o/Art_Vp.o" \
  "$B/o/Art_Cli.o" \
  "$B/o/Art_Stream.o" \
  "$B/o/Art_Jpeg.o" \
  "$B/o/Art_Png.o" \
  "$B/o/Art_Gif.o" \
  "$B/o/Art_Bmp.o" \
  "$B/o/Art_Webp.o" \
  "$B/o/Art_Decode.o" \
  "$B/o/Art_Render.o" \
  "$B/o/Art_Paint.o" \
  "$B/o/Art_Main.o" \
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
