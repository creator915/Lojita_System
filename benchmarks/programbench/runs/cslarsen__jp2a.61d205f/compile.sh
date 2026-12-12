#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Jp"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Types.olean" -c "$B/c/Jp_Types.c" "src/Jp/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Types.c" -o "$B/o/Jp_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Parser.olean" -c "$B/c/Jp_Parser.c" "src/Jp/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Parser.c" -o "$B/o/Jp_Parser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Inverse.olean" -c "$B/c/Jp_Inverse.c" "src/Jp/Inverse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Inverse.c" -o "$B/o/Jp_Inverse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Entropy.olean" -c "$B/c/Jp_Entropy.c" "src/Jp/Entropy.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Entropy.c" -o "$B/o/Jp_Entropy.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Jpeg.olean" -c "$B/c/Jp_Jpeg.c" "src/Jp/Jpeg.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Jpeg.c" -o "$B/o/Jp_Jpeg.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Url.olean" -c "$B/c/Jp_Url.c" "src/Jp/Url.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Url.c" -o "$B/o/Jp_Url.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Paint.olean" -c "$B/c/Jp_Paint.c" "src/Jp/Paint.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Paint.c" -o "$B/o/Jp_Paint.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jp/Main.olean" -c "$B/c/Jp_Main.c" "src/Jp/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jp_Main.c" -o "$B/o/Jp_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Jp_Types.o" \
  "$B/o/Jp_Parser.o" \
  "$B/o/Jp_Inverse.o" \
  "$B/o/Jp_Entropy.o" \
  "$B/o/Jp_Jpeg.o" \
  "$B/o/Jp_Url.o" \
  "$B/o/Jp_Paint.o" \
  "$B/o/Jp_Main.o" \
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
