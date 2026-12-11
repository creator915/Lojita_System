#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Jq"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Types.olean" -c "$B/c/Jq_Types.c" "src/Jq/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Types.c" -o "$B/o/Jq_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Core.olean" -c "$B/c/Jq_Core.c" "src/Jq/Core.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Core.c" -o "$B/o/Jq_Core.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Ops.olean" -c "$B/c/Jq_Ops.c" "src/Jq/Ops.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Ops.c" -o "$B/o/Jq_Ops.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Json.olean" -c "$B/c/Jq_Json.c" "src/Jq/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Json.c" -o "$B/o/Jq_Json.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Paths.olean" -c "$B/c/Jq_Paths.c" "src/Jq/Paths.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Paths.c" -o "$B/o/Jq_Paths.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Regex.olean" -c "$B/c/Jq_Regex.c" "src/Jq/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Regex.c" -o "$B/o/Jq_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Strings.olean" -c "$B/c/Jq_Strings.c" "src/Jq/Strings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Strings.c" -o "$B/o/Jq_Strings.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Builtin.olean" -c "$B/c/Jq_Builtin.c" "src/Jq/Builtin.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Builtin.c" -o "$B/o/Jq_Builtin.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Higher.olean" -c "$B/c/Jq_Higher.c" "src/Jq/Higher.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Higher.c" -o "$B/o/Jq_Higher.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Eval.olean" -c "$B/c/Jq_Eval.c" "src/Jq/Eval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Eval.c" -o "$B/o/Jq_Eval.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Parser.olean" -c "$B/c/Jq_Parser.c" "src/Jq/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Parser.c" -o "$B/o/Jq_Parser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Cli.olean" -c "$B/c/Jq_Cli.c" "src/Jq/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Cli.c" -o "$B/o/Jq_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Debug.olean" -c "$B/c/Jq_Debug.c" "src/Jq/Debug.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Debug.c" -o "$B/o/Jq_Debug.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/TestRunner.olean" -c "$B/c/Jq_TestRunner.c" "src/Jq/TestRunner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_TestRunner.c" -o "$B/o/Jq_TestRunner.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Driver.olean" -c "$B/c/Jq_Driver.c" "src/Jq/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Driver.c" -o "$B/o/Jq_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Jq/Main.olean" -c "$B/c/Jq_Main.c" "src/Jq/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jq_Main.c" -o "$B/o/Jq_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Jq_Types.o" \
  "$B/o/Jq_Core.o" \
  "$B/o/Jq_Ops.o" \
  "$B/o/Jq_Json.o" \
  "$B/o/Jq_Paths.o" \
  "$B/o/Jq_Regex.o" \
  "$B/o/Jq_Strings.o" \
  "$B/o/Jq_Builtin.o" \
  "$B/o/Jq_Higher.o" \
  "$B/o/Jq_Eval.o" \
  "$B/o/Jq_Parser.o" \
  "$B/o/Jq_Cli.o" \
  "$B/o/Jq_Debug.o" \
  "$B/o/Jq_TestRunner.o" \
  "$B/o/Jq_Driver.o" \
  "$B/o/Jq_Main.o" \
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
