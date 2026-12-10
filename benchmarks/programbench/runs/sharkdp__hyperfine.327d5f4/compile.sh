#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Fine"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Types.olean" -c "$B/c/Fine_Types.c" "src/Fine/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Types.c" -o "$B/o/Fine_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Planner.olean" -c "$B/c/Fine_Planner.c" "src/Fine/Planner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Planner.c" -o "$B/o/Fine_Planner.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Script.olean" -c "$B/c/Fine_Script.c" "src/Fine/Script.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Script.c" -o "$B/o/Fine_Script.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Syntax.olean" -c "$B/c/Fine_Syntax.c" "src/Fine/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Syntax.c" -o "$B/o/Fine_Syntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Glob.olean" -c "$B/c/Fine_Glob.c" "src/Fine/Glob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Glob.c" -o "$B/o/Fine_Glob.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Report.olean" -c "$B/c/Fine_Report.c" "src/Fine/Report.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Report.c" -o "$B/o/Fine_Report.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Builtins.olean" -c "$B/c/Fine_Builtins.c" "src/Fine/Builtins.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Builtins.c" -o "$B/o/Fine_Builtins.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Process.olean" -c "$B/c/Fine_Process.c" "src/Fine/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Process.c" -o "$B/o/Fine_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Support.olean" -c "$B/c/Fine_Support.c" "src/Fine/Support.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Support.c" -o "$B/o/Fine_Support.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Control.olean" -c "$B/c/Fine_Control.c" "src/Fine/Control.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Control.c" -o "$B/o/Fine_Control.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Subst.olean" -c "$B/c/Fine_Subst.c" "src/Fine/Subst.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Subst.c" -o "$B/o/Fine_Subst.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Worker.olean" -c "$B/c/Fine_Worker.c" "src/Fine/Worker.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Worker.c" -o "$B/o/Fine_Worker.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Help.olean" -c "$B/c/Fine_Help.c" "src/Fine/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Help.c" -o "$B/o/Fine_Help.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Cli.olean" -c "$B/c/Fine_Cli.c" "src/Fine/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Cli.c" -o "$B/o/Fine_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Engine.olean" -c "$B/c/Fine_Engine.c" "src/Fine/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Engine.c" -o "$B/o/Fine_Engine.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Payload.olean" -c "$B/c/Fine_Payload.c" "src/Fine/Payload.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Payload.c" -o "$B/o/Fine_Payload.o"
"$TC/bin/lean" -R src -o "$B/lean/Fine/Main.olean" -c "$B/c/Fine_Main.c" "src/Fine/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fine_Main.c" -o "$B/o/Fine_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Fine_Types.o" \
  "$B/o/Fine_Planner.o" \
  "$B/o/Fine_Script.o" \
  "$B/o/Fine_Syntax.o" \
  "$B/o/Fine_Glob.o" \
  "$B/o/Fine_Report.o" \
  "$B/o/Fine_Builtins.o" \
  "$B/o/Fine_Process.o" \
  "$B/o/Fine_Support.o" \
  "$B/o/Fine_Control.o" \
  "$B/o/Fine_Subst.o" \
  "$B/o/Fine_Worker.o" \
  "$B/o/Fine_Help.o" \
  "$B/o/Fine_Cli.o" \
  "$B/o/Fine_Engine.o" \
  "$B/o/Fine_Payload.o" \
  "$B/o/Fine_Main.o" \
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
