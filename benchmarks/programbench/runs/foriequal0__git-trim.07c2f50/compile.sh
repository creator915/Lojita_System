#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Trim"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Types.olean" -c "$B/c/Trim_Types.c" "src/Trim/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Types.c" -o "$B/o/Trim_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Flow.olean" -c "$B/c/Trim_Flow.c" "src/Trim/Flow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Flow.c" -o "$B/o/Trim_Flow.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Config.olean" -c "$B/c/Trim_Config.c" "src/Trim/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Config.c" -o "$B/o/Trim_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Repo.olean" -c "$B/c/Trim_Repo.c" "src/Trim/Repo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Repo.c" -o "$B/o/Trim_Repo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Glob.olean" -c "$B/c/Trim_Glob.c" "src/Trim/Glob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Glob.c" -o "$B/o/Trim_Glob.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Plan.olean" -c "$B/c/Trim_Plan.c" "src/Trim/Plan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Plan.c" -o "$B/o/Trim_Plan.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Actions.olean" -c "$B/c/Trim_Actions.c" "src/Trim/Actions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Actions.c" -o "$B/o/Trim_Actions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Runtime.olean" -c "$B/c/Trim_Runtime.c" "src/Trim/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Runtime.c" -o "$B/o/Trim_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Display.olean" -c "$B/c/Trim_Display.c" "src/Trim/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Display.c" -o "$B/o/Trim_Display.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Cli.olean" -c "$B/c/Trim_Cli.c" "src/Trim/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Cli.c" -o "$B/o/Trim_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Diagnostic.olean" -c "$B/c/Trim_Diagnostic.c" "src/Trim/Diagnostic.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Diagnostic.c" -o "$B/o/Trim_Diagnostic.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Trim/Main.olean" -c "$B/c/Trim_Main.c" "src/Trim/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Trim_Main.c" -o "$B/o/Trim_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Trim_Types.o" \
  "$B/o/Trim_Flow.o" \
  "$B/o/Trim_Config.o" \
  "$B/o/Trim_Repo.o" \
  "$B/o/Trim_Glob.o" \
  "$B/o/Trim_Plan.o" \
  "$B/o/Trim_Actions.o" \
  "$B/o/Trim_Runtime.o" \
  "$B/o/Trim_Display.o" \
  "$B/o/Trim_Cli.o" \
  "$B/o/Trim_Diagnostic.o" \
  "$B/o/Trim_Main.o" \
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
