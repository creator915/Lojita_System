#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/RunKit"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Types.olean" -c "$B/c/RunKit_Types.c" "src/RunKit/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Types.c" -o "$B/o/RunKit_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Host.olean" -c "$B/c/RunKit_Host.c" "src/RunKit/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Host.c" -o "$B/o/RunKit_Host.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Input.olean" -c "$B/c/RunKit_Input.c" "src/RunKit/Input.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Input.c" -o "$B/o/RunKit_Input.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Scratch.olean" -c "$B/c/RunKit_Scratch.c" "src/RunKit/Scratch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Scratch.c" -o "$B/o/RunKit_Scratch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Compiled.olean" -c "$B/c/RunKit_Compiled.c" "src/RunKit/Compiled.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Compiled.c" -o "$B/o/RunKit_Compiled.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Process.olean" -c "$B/c/RunKit_Process.c" "src/RunKit/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Process.c" -o "$B/o/RunKit_Process.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Scripts.olean" -c "$B/c/RunKit_Scripts.c" "src/RunKit/Scripts.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Scripts.c" -o "$B/o/RunKit_Scripts.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Cli.olean" -c "$B/c/RunKit_Cli.c" "src/RunKit/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Cli.c" -o "$B/o/RunKit_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Editor.olean" -c "$B/c/RunKit_Editor.c" "src/RunKit/Editor.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Editor.c" -o "$B/o/RunKit_Editor.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Runner.olean" -c "$B/c/RunKit_Runner.c" "src/RunKit/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Runner.c" -o "$B/o/RunKit_Runner.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Detect.olean" -c "$B/c/RunKit_Detect.c" "src/RunKit/Detect.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Detect.c" -o "$B/o/RunKit_Detect.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Capture.olean" -c "$B/c/RunKit_Capture.c" "src/RunKit/Capture.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Capture.c" -o "$B/o/RunKit_Capture.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Sessions.olean" -c "$B/c/RunKit_Sessions.c" "src/RunKit/Sessions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Sessions.c" -o "$B/o/RunKit_Sessions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Repl.olean" -c "$B/c/RunKit_Repl.c" "src/RunKit/Repl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Repl.c" -o "$B/o/RunKit_Repl.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/RunKit/Main.olean" -c "$B/c/RunKit_Main.c" "src/RunKit/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RunKit_Main.c" -o "$B/o/RunKit_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/RunKit_Types.o" \
  "$B/o/RunKit_Host.o" \
  "$B/o/RunKit_Input.o" \
  "$B/o/RunKit_Scratch.o" \
  "$B/o/RunKit_Compiled.o" \
  "$B/o/RunKit_Process.o" \
  "$B/o/RunKit_Scripts.o" \
  "$B/o/RunKit_Cli.o" \
  "$B/o/RunKit_Editor.o" \
  "$B/o/RunKit_Runner.o" \
  "$B/o/RunKit_Detect.o" \
  "$B/o/RunKit_Capture.o" \
  "$B/o/RunKit_Sessions.o" \
  "$B/o/RunKit_Repl.o" \
  "$B/o/RunKit_Main.o" \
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
