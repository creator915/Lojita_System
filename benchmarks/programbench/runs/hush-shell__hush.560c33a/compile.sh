#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Hush"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Raw.olean" -c "$B/c/Hush_Raw.c" "src/Hush/Raw.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Raw.c" -o "$B/o/Hush_Raw.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/CmdFS.olean" -c "$B/c/Hush_CmdFS.c" "src/Hush/CmdFS.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_CmdFS.c" -o "$B/o/Hush_CmdFS.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Types.olean" -c "$B/c/Hush_Types.c" "src/Hush/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Types.c" -o "$B/o/Hush_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Glob.olean" -c "$B/c/Hush_Glob.c" "src/Hush/Glob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Glob.c" -o "$B/o/Hush_Glob.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/CmdWords.olean" -c "$B/c/Hush_CmdWords.c" "src/Hush/CmdWords.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_CmdWords.c" -o "$B/o/Hush_CmdWords.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/CmdPlan.olean" -c "$B/c/Hush_CmdPlan.c" "src/Hush/CmdPlan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_CmdPlan.c" -o "$B/o/Hush_CmdPlan.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/CmdExec.olean" -c "$B/c/Hush_CmdExec.c" "src/Hush/CmdExec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_CmdExec.c" -o "$B/o/Hush_CmdExec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Command.olean" -c "$B/c/Hush_Command.c" "src/Hush/Command.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Command.c" -o "$B/o/Hush_Command.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/CmdWire.olean" -c "$B/c/Hush_CmdWire.c" "src/Hush/CmdWire.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_CmdWire.c" -o "$B/o/Hush_CmdWire.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Async.olean" -c "$B/c/Hush_Async.c" "src/Hush/Async.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Async.c" -o "$B/o/Hush_Async.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Colorize.olean" -c "$B/c/Hush_Colorize.c" "src/Hush/Colorize.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Colorize.c" -o "$B/o/Hush_Colorize.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Cli.olean" -c "$B/c/Hush_Cli.c" "src/Hush/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Cli.c" -o "$B/o/Hush_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Regex.olean" -c "$B/c/Hush_Regex.c" "src/Hush/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Regex.c" -o "$B/o/Hush_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Number.olean" -c "$B/c/Hush_Number.c" "src/Hush/Number.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Number.c" -o "$B/o/Hush_Number.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Runtime.olean" -c "$B/c/Hush_Runtime.c" "src/Hush/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Runtime.c" -o "$B/o/Hush_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Ops.olean" -c "$B/c/Hush_Ops.c" "src/Hush/Ops.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Ops.c" -o "$B/o/Hush_Ops.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Engine.olean" -c "$B/c/Hush_Engine.c" "src/Hush/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Engine.c" -o "$B/o/Hush_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Driver.olean" -c "$B/c/Hush_Driver.c" "src/Hush/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Driver.c" -o "$B/o/Hush_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/FormatCommand.olean" -c "$B/c/Hush_FormatCommand.c" "src/Hush/FormatCommand.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_FormatCommand.c" -o "$B/o/Hush_FormatCommand.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/FormatLayout.olean" -c "$B/c/Hush_FormatLayout.c" "src/Hush/FormatLayout.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_FormatLayout.c" -o "$B/o/Hush_FormatLayout.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Format.olean" -c "$B/c/Hush_Format.c" "src/Hush/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Format.c" -o "$B/o/Hush_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Lex.olean" -c "$B/c/Hush_Lex.c" "src/Hush/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Lex.c" -o "$B/o/Hush_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/RandomStream.olean" -c "$B/c/Hush_RandomStream.c" "src/Hush/RandomStream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_RandomStream.c" -o "$B/o/Hush_RandomStream.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/ExtraOs.olean" -c "$B/c/Hush_ExtraOs.c" "src/Hush/ExtraOs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_ExtraOs.c" -o "$B/o/Hush_ExtraOs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Parse.olean" -c "$B/c/Hush_Parse.c" "src/Hush/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Parse.c" -o "$B/o/Hush_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/RegexBridge.olean" -c "$B/c/Hush_RegexBridge.c" "src/Hush/RegexBridge.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_RegexBridge.c" -o "$B/o/Hush_RegexBridge.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/ExtraBytes.olean" -c "$B/c/Hush_ExtraBytes.c" "src/Hush/ExtraBytes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_ExtraBytes.c" -o "$B/o/Hush_ExtraBytes.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/ExtraDecimal.olean" -c "$B/c/Hush_ExtraDecimal.c" "src/Hush/ExtraDecimal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_ExtraDecimal.c" -o "$B/o/Hush_ExtraDecimal.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/ExtraJson.olean" -c "$B/c/Hush_ExtraJson.c" "src/Hush/ExtraJson.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_ExtraJson.c" -o "$B/o/Hush_ExtraJson.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Extra.olean" -c "$B/c/Hush_Extra.c" "src/Hush/Extra.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Extra.c" -o "$B/o/Hush_Extra.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Builtins.olean" -c "$B/c/Hush_Builtins.c" "src/Hush/Builtins.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Builtins.c" -o "$B/o/Hush_Builtins.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Bridge.olean" -c "$B/c/Hush_Bridge.c" "src/Hush/Bridge.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Bridge.c" -o "$B/o/Hush_Bridge.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Hush/Main.olean" -c "$B/c/Hush_Main.c" "src/Hush/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hush_Main.c" -o "$B/o/Hush_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Hush_Raw.o" \
  "$B/o/Hush_CmdFS.o" \
  "$B/o/Hush_Types.o" \
  "$B/o/Hush_Glob.o" \
  "$B/o/Hush_CmdWords.o" \
  "$B/o/Hush_CmdPlan.o" \
  "$B/o/Hush_CmdExec.o" \
  "$B/o/Hush_Command.o" \
  "$B/o/Hush_CmdWire.o" \
  "$B/o/Hush_Async.o" \
  "$B/o/Hush_Colorize.o" \
  "$B/o/Hush_Cli.o" \
  "$B/o/Hush_Regex.o" \
  "$B/o/Hush_Number.o" \
  "$B/o/Hush_Runtime.o" \
  "$B/o/Hush_Ops.o" \
  "$B/o/Hush_Engine.o" \
  "$B/o/Hush_Driver.o" \
  "$B/o/Hush_FormatCommand.o" \
  "$B/o/Hush_FormatLayout.o" \
  "$B/o/Hush_Format.o" \
  "$B/o/Hush_Lex.o" \
  "$B/o/Hush_RandomStream.o" \
  "$B/o/Hush_ExtraOs.o" \
  "$B/o/Hush_Parse.o" \
  "$B/o/Hush_RegexBridge.o" \
  "$B/o/Hush_ExtraBytes.o" \
  "$B/o/Hush_ExtraDecimal.o" \
  "$B/o/Hush_ExtraJson.o" \
  "$B/o/Hush_Extra.o" \
  "$B/o/Hush_Builtins.o" \
  "$B/o/Hush_Bridge.o" \
  "$B/o/Hush_Main.o" \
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
