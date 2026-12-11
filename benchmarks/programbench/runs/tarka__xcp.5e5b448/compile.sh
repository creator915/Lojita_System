#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Xcp"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Types.olean" -c "$B/c/Xcp_Types.c" "src/Xcp/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Types.c" -o "$B/o/Xcp_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Platform.olean" -c "$B/c/Xcp_Platform.c" "src/Xcp/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Platform.c" -o "$B/o/Xcp_Platform.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Patterns.olean" -c "$B/c/Xcp_Patterns.c" "src/Xcp/Patterns.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Patterns.c" -o "$B/o/Xcp_Patterns.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Plan.olean" -c "$B/c/Xcp_Plan.c" "src/Xcp/Plan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Plan.c" -o "$B/o/Xcp_Plan.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Values.olean" -c "$B/c/Xcp_Values.c" "src/Xcp/Values.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Values.c" -o "$B/o/Xcp_Values.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Progress.olean" -c "$B/c/Xcp_Progress.c" "src/Xcp/Progress.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Progress.c" -o "$B/o/Xcp_Progress.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Files.olean" -c "$B/c/Xcp_Files.c" "src/Xcp/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Files.c" -o "$B/o/Xcp_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Help.olean" -c "$B/c/Xcp_Help.c" "src/Xcp/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Help.c" -o "$B/o/Xcp_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Cli.olean" -c "$B/c/Xcp_Cli.c" "src/Xcp/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Cli.c" -o "$B/o/Xcp_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Pool.olean" -c "$B/c/Xcp_Pool.c" "src/Xcp/Pool.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Pool.c" -o "$B/o/Xcp_Pool.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Engine.olean" -c "$B/c/Xcp_Engine.c" "src/Xcp/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Engine.c" -o "$B/o/Xcp_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xcp/Main.olean" -c "$B/c/Xcp_Main.c" "src/Xcp/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xcp_Main.c" -o "$B/o/Xcp_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Xcp_Types.o" \
  "$B/o/Xcp_Platform.o" \
  "$B/o/Xcp_Patterns.o" \
  "$B/o/Xcp_Plan.o" \
  "$B/o/Xcp_Values.o" \
  "$B/o/Xcp_Progress.o" \
  "$B/o/Xcp_Files.o" \
  "$B/o/Xcp_Help.o" \
  "$B/o/Xcp_Cli.o" \
  "$B/o/Xcp_Pool.o" \
  "$B/o/Xcp_Engine.o" \
  "$B/o/Xcp_Main.o" \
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
