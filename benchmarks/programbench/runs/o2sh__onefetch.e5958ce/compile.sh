#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Fetch"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Types.olean" -c "$B/c/Fetch_Types.c" "src/Fetch/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Types.c" -o "$B/o/Fetch_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Document.olean" -c "$B/c/Fetch_Document.c" "src/Fetch/Document.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Document.c" -o "$B/o/Fetch_Document.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Patterns.olean" -c "$B/c/Fetch_Patterns.c" "src/Fetch/Patterns.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Patterns.c" -o "$B/o/Fetch_Patterns.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/SystemIO.olean" -c "$B/c/Fetch_SystemIO.c" "src/Fetch/SystemIO.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_SystemIO.c" -o "$B/o/Fetch_SystemIO.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Inflate.olean" -c "$B/c/Fetch_Inflate.c" "src/Fetch/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Inflate.c" -o "$B/o/Fetch_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Png.olean" -c "$B/c/Fetch_Png.c" "src/Fetch/Png.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Png.c" -o "$B/o/Fetch_Png.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Cli.olean" -c "$B/c/Fetch_Cli.c" "src/Fetch/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Cli.c" -o "$B/o/Fetch_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Logos.olean" -c "$B/c/Fetch_Logos.c" "src/Fetch/Logos.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Logos.c" -o "$B/o/Fetch_Logos.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Sources.olean" -c "$B/c/Fetch_Sources.c" "src/Fetch/Sources.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Sources.c" -o "$B/o/Fetch_Sources.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Image.olean" -c "$B/c/Fetch_Image.c" "src/Fetch/Image.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Image.c" -o "$B/o/Fetch_Image.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Manual.olean" -c "$B/c/Fetch_Manual.c" "src/Fetch/Manual.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Manual.c" -o "$B/o/Fetch_Manual.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Repository.olean" -c "$B/c/Fetch_Repository.c" "src/Fetch/Repository.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Repository.c" -o "$B/o/Fetch_Repository.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Terminal.olean" -c "$B/c/Fetch_Terminal.c" "src/Fetch/Terminal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Terminal.c" -o "$B/o/Fetch_Terminal.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Fetch/Main.olean" -c "$B/c/Fetch_Main.c" "src/Fetch/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fetch_Main.c" -o "$B/o/Fetch_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Fetch_Types.o" \
  "$B/o/Fetch_Document.o" \
  "$B/o/Fetch_Patterns.o" \
  "$B/o/Fetch_SystemIO.o" \
  "$B/o/Fetch_Inflate.o" \
  "$B/o/Fetch_Png.o" \
  "$B/o/Fetch_Cli.o" \
  "$B/o/Fetch_Logos.o" \
  "$B/o/Fetch_Sources.o" \
  "$B/o/Fetch_Image.o" \
  "$B/o/Fetch_Manual.o" \
  "$B/o/Fetch_Repository.o" \
  "$B/o/Fetch_Terminal.o" \
  "$B/o/Fetch_Main.o" \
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
