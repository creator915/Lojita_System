#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/LJ"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Types.olean" -c "$B/c/LJ_Types.c" "src/LJ/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Types.c" -o "$B/o/LJ_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Options.olean" -c "$B/c/LJ_Options.c" "src/LJ/Options.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Options.c" -o "$B/o/LJ_Options.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Numeric.olean" -c "$B/c/LJ_Numeric.c" "src/LJ/Numeric.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Numeric.c" -o "$B/o/LJ_Numeric.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Parse.olean" -c "$B/c/LJ_Parse.c" "src/LJ/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Parse.c" -o "$B/o/LJ_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Foreign.olean" -c "$B/c/LJ_Foreign.c" "src/LJ/Foreign.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Foreign.c" -o "$B/o/LJ_Foreign.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Strings.olean" -c "$B/c/LJ_Strings.c" "src/LJ/Strings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Strings.c" -o "$B/o/LJ_Strings.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Core.olean" -c "$B/c/LJ_Core.c" "src/LJ/Core.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Core.c" -o "$B/o/LJ_Core.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Env.olean" -c "$B/c/LJ_Env.c" "src/LJ/Env.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Env.c" -o "$B/o/LJ_Env.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Buffer.olean" -c "$B/c/LJ_Buffer.c" "src/LJ/Buffer.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Buffer.c" -o "$B/o/LJ_Buffer.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Tables.olean" -c "$B/c/LJ_Tables.c" "src/LJ/Tables.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Tables.c" -o "$B/o/LJ_Tables.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/SystemIO.olean" -c "$B/c/LJ_SystemIO.c" "src/LJ/SystemIO.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_SystemIO.c" -o "$B/o/LJ_SystemIO.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Dump.olean" -c "$B/c/LJ_Dump.c" "src/LJ/Dump.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Dump.c" -o "$B/o/LJ_Dump.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Ops.olean" -c "$B/c/LJ_Ops.c" "src/LJ/Ops.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Ops.c" -o "$B/o/LJ_Ops.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Eval.olean" -c "$B/c/LJ_Eval.c" "src/LJ/Eval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Eval.c" -o "$B/o/LJ_Eval.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Runner.olean" -c "$B/c/LJ_Runner.c" "src/LJ/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Runner.c" -o "$B/o/LJ_Runner.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Inspect.olean" -c "$B/c/LJ_Inspect.c" "src/LJ/Inspect.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Inspect.c" -o "$B/o/LJ_Inspect.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Setup.olean" -c "$B/c/LJ_Setup.c" "src/LJ/Setup.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Setup.c" -o "$B/o/LJ_Setup.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Load.olean" -c "$B/c/LJ_Load.c" "src/LJ/Load.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Load.c" -o "$B/o/LJ_Load.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Library.olean" -c "$B/c/LJ_Library.c" "src/LJ/Library.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Library.c" -o "$B/o/LJ_Library.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/LJ/Main.olean" -c "$B/c/LJ_Main.c" "src/LJ/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/LJ_Main.c" -o "$B/o/LJ_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/LJ_Types.o" \
  "$B/o/LJ_Options.o" \
  "$B/o/LJ_Numeric.o" \
  "$B/o/LJ_Parse.o" \
  "$B/o/LJ_Foreign.o" \
  "$B/o/LJ_Strings.o" \
  "$B/o/LJ_Core.o" \
  "$B/o/LJ_Env.o" \
  "$B/o/LJ_Buffer.o" \
  "$B/o/LJ_Tables.o" \
  "$B/o/LJ_SystemIO.o" \
  "$B/o/LJ_Dump.o" \
  "$B/o/LJ_Ops.o" \
  "$B/o/LJ_Eval.o" \
  "$B/o/LJ_Runner.o" \
  "$B/o/LJ_Inspect.o" \
  "$B/o/LJ_Setup.o" \
  "$B/o/LJ_Load.o" \
  "$B/o/LJ_Library.o" \
  "$B/o/LJ_Main.o" \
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
