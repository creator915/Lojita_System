#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ditaa"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Types.olean" -c "$B/c/Ditaa_Types.c" "src/Ditaa/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Types.c" -o "$B/o/Ditaa_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Font.olean" -c "$B/c/Ditaa_Font.c" "src/Ditaa/Font.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Font.c" -o "$B/o/Ditaa_Font.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Markup.olean" -c "$B/c/Ditaa_Markup.c" "src/Ditaa/Markup.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Markup.c" -o "$B/o/Ditaa_Markup.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Svg.olean" -c "$B/c/Ditaa_Svg.c" "src/Ditaa/Svg.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Svg.c" -o "$B/o/Ditaa_Svg.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Deflate.olean" -c "$B/c/Ditaa_Deflate.c" "src/Ditaa/Deflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Deflate.c" -o "$B/o/Ditaa_Deflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Input.olean" -c "$B/c/Ditaa_Input.c" "src/Ditaa/Input.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Input.c" -o "$B/o/Ditaa_Input.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Trace.olean" -c "$B/c/Ditaa_Trace.c" "src/Ditaa/Trace.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Trace.c" -o "$B/o/Ditaa_Trace.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Text.olean" -c "$B/c/Ditaa_Text.c" "src/Ditaa/Text.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Text.c" -o "$B/o/Ditaa_Text.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Glyphs.olean" -c "$B/c/Ditaa_Glyphs.c" "src/Ditaa/Glyphs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Glyphs.c" -o "$B/o/Ditaa_Glyphs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Faces.olean" -c "$B/c/Ditaa_Faces.c" "src/Ditaa/Faces.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Faces.c" -o "$B/o/Ditaa_Faces.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Raster.olean" -c "$B/c/Ditaa_Raster.c" "src/Ditaa/Raster.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Raster.c" -o "$B/o/Ditaa_Raster.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Png.olean" -c "$B/c/Ditaa_Png.c" "src/Ditaa/Png.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Png.c" -o "$B/o/Ditaa_Png.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Arguments.olean" -c "$B/c/Ditaa_Arguments.c" "src/Ditaa/Arguments.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Arguments.c" -o "$B/o/Ditaa_Arguments.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Geometry.olean" -c "$B/c/Ditaa_Geometry.c" "src/Ditaa/Geometry.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Geometry.c" -o "$B/o/Ditaa_Geometry.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ditaa/Main.olean" -c "$B/c/Ditaa_Main.c" "src/Ditaa/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ditaa_Main.c" -o "$B/o/Ditaa_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ditaa_Types.o" \
  "$B/o/Ditaa_Font.o" \
  "$B/o/Ditaa_Markup.o" \
  "$B/o/Ditaa_Svg.o" \
  "$B/o/Ditaa_Deflate.o" \
  "$B/o/Ditaa_Input.o" \
  "$B/o/Ditaa_Trace.o" \
  "$B/o/Ditaa_Text.o" \
  "$B/o/Ditaa_Glyphs.o" \
  "$B/o/Ditaa_Faces.o" \
  "$B/o/Ditaa_Raster.o" \
  "$B/o/Ditaa_Png.o" \
  "$B/o/Ditaa_Arguments.o" \
  "$B/o/Ditaa_Geometry.o" \
  "$B/o/Ditaa_Main.o" \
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
