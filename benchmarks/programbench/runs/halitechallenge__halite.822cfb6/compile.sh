#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Arena"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Types.olean" -c "$B/c/Arena_Types.c" "src/Arena/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Types.c" -o "$B/o/Arena_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Sys.olean" -c "$B/c/Arena_Sys.c" "src/Arena/Sys.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Sys.c" -o "$B/o/Arena_Sys.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Wire.olean" -c "$B/c/Arena_Wire.c" "src/Arena/Wire.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Wire.c" -o "$B/o/Arena_Wire.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Step.olean" -c "$B/c/Arena_Step.c" "src/Arena/Step.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Step.c" -o "$B/o/Arena_Step.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Cli.olean" -c "$B/c/Arena_Cli.c" "src/Arena/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Cli.c" -o "$B/o/Arena_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Twist.olean" -c "$B/c/Arena_Twist.c" "src/Arena/Twist.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Twist.c" -o "$B/o/Arena_Twist.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Terrain.olean" -c "$B/c/Arena_Terrain.c" "src/Arena/Terrain.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Terrain.c" -o "$B/o/Arena_Terrain.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Child.olean" -c "$B/c/Arena_Child.c" "src/Arena/Child.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Child.c" -o "$B/o/Arena_Child.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Match.olean" -c "$B/c/Arena_Match.c" "src/Arena/Match.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Match.c" -o "$B/o/Arena_Match.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Arena/Main.olean" -c "$B/c/Arena_Main.c" "src/Arena/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Arena_Main.c" -o "$B/o/Arena_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Arena_Types.o" \
  "$B/o/Arena_Sys.o" \
  "$B/o/Arena_Wire.o" \
  "$B/o/Arena_Step.o" \
  "$B/o/Arena_Cli.o" \
  "$B/o/Arena_Twist.o" \
  "$B/o/Arena_Terrain.o" \
  "$B/o/Arena_Child.o" \
  "$B/o/Arena_Match.o" \
  "$B/o/Arena_Main.o" \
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
