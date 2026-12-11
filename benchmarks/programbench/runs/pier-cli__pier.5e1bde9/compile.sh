#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Pier"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Types.olean" -c "$B/c/Pier_Types.c" "src/Pier/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Types.c" -o "$B/o/Pier_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Host.olean" -c "$B/c/Pier_Host.c" "src/Pier/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Host.c" -o "$B/o/Pier_Host.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Words.olean" -c "$B/c/Pier_Words.c" "src/Pier/Words.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Words.c" -o "$B/o/Pier_Words.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Flow.olean" -c "$B/c/Pier_Flow.c" "src/Pier/Flow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Flow.c" -o "$B/o/Pier_Flow.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Help.olean" -c "$B/c/Pier_Help.c" "src/Pier/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Help.c" -o "$B/o/Pier_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Args.olean" -c "$B/c/Pier_Args.c" "src/Pier/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Args.c" -o "$B/o/Pier_Args.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Toml.olean" -c "$B/c/Pier_Toml.c" "src/Pier/Toml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Toml.c" -o "$B/o/Pier_Toml.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Display.olean" -c "$B/c/Pier_Display.c" "src/Pier/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Display.c" -o "$B/o/Pier_Display.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Catalog.olean" -c "$B/c/Pier_Catalog.c" "src/Pier/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Catalog.c" -o "$B/o/Pier_Catalog.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Run.olean" -c "$B/c/Pier_Run.c" "src/Pier/Run.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Run.c" -o "$B/o/Pier_Run.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pier/Main.olean" -c "$B/c/Pier_Main.c" "src/Pier/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pier_Main.c" -o "$B/o/Pier_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Pier_Types.o" \
  "$B/o/Pier_Host.o" \
  "$B/o/Pier_Words.o" \
  "$B/o/Pier_Flow.o" \
  "$B/o/Pier_Help.o" \
  "$B/o/Pier_Args.o" \
  "$B/o/Pier_Toml.o" \
  "$B/o/Pier_Display.o" \
  "$B/o/Pier_Catalog.o" \
  "$B/o/Pier_Run.o" \
  "$B/o/Pier_Main.o" \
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
