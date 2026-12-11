#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/FdFind"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Types.olean" -c "$B/c/FdFind_Types.c" "src/FdFind/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Types.c" -o "$B/o/FdFind_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/CliOptions.olean" -c "$B/c/FdFind_CliOptions.c" "src/FdFind/CliOptions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_CliOptions.c" -o "$B/o/FdFind_CliOptions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Unicode.olean" -c "$B/c/FdFind_Unicode.c" "src/FdFind/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Unicode.c" -o "$B/o/FdFind_Unicode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/CharSets.olean" -c "$B/c/FdFind_CharSets.c" "src/FdFind/CharSets.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_CharSets.c" -o "$B/o/FdFind_CharSets.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/RxMachine.olean" -c "$B/c/FdFind_RxMachine.c" "src/FdFind/RxMachine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_RxMachine.c" -o "$B/o/FdFind_RxMachine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/PatternInput.olean" -c "$B/c/FdFind_PatternInput.c" "src/FdFind/PatternInput.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_PatternInput.c" -o "$B/o/FdFind_PatternInput.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/RegexAtom.olean" -c "$B/c/FdFind_RegexAtom.c" "src/FdFind/RegexAtom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_RegexAtom.c" -o "$B/o/FdFind_RegexAtom.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/RegexClass.olean" -c "$B/c/FdFind_RegexClass.c" "src/FdFind/RegexClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_RegexClass.c" -o "$B/o/FdFind_RegexClass.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Regex.olean" -c "$B/c/FdFind_Regex.c" "src/FdFind/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Regex.c" -o "$B/o/FdFind_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Glob.olean" -c "$B/c/FdFind_Glob.c" "src/FdFind/Glob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Glob.c" -o "$B/o/FdFind_Glob.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Pattern.olean" -c "$B/c/FdFind_Pattern.c" "src/FdFind/Pattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Pattern.c" -o "$B/o/FdFind_Pattern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/IgnoreRules.olean" -c "$B/c/FdFind_IgnoreRules.c" "src/FdFind/IgnoreRules.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_IgnoreRules.c" -o "$B/o/FdFind_IgnoreRules.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Ignore.olean" -c "$B/c/FdFind_Ignore.c" "src/FdFind/Ignore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Ignore.c" -o "$B/o/FdFind_Ignore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/CliDiag.olean" -c "$B/c/FdFind_CliDiag.c" "src/FdFind/CliDiag.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_CliDiag.c" -o "$B/o/FdFind_CliDiag.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/CliActions.olean" -c "$B/c/FdFind_CliActions.c" "src/FdFind/CliActions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_CliActions.c" -o "$B/o/FdFind_CliActions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/OutProc.olean" -c "$B/c/FdFind_OutProc.c" "src/FdFind/OutProc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_OutProc.c" -o "$B/o/FdFind_OutProc.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/OutWriter.olean" -c "$B/c/FdFind_OutWriter.c" "src/FdFind/OutWriter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_OutWriter.c" -o "$B/o/FdFind_OutWriter.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/OutExec.olean" -c "$B/c/FdFind_OutExec.c" "src/FdFind/OutExec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_OutExec.c" -o "$B/o/FdFind_OutExec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Flow.olean" -c "$B/c/FdFind_Flow.c" "src/FdFind/Flow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Flow.c" -o "$B/o/FdFind_Flow.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Runtime.olean" -c "$B/c/FdFind_Runtime.c" "src/FdFind/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Runtime.c" -o "$B/o/FdFind_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/MetaTime.olean" -c "$B/c/FdFind_MetaTime.c" "src/FdFind/MetaTime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_MetaTime.c" -o "$B/o/FdFind_MetaTime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/MetaZone.olean" -c "$B/c/FdFind_MetaZone.c" "src/FdFind/MetaZone.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_MetaZone.c" -o "$B/o/FdFind_MetaZone.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/OutTemplate.olean" -c "$B/c/FdFind_OutTemplate.c" "src/FdFind/OutTemplate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_OutTemplate.c" -o "$B/o/FdFind_OutTemplate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/OutColor.olean" -c "$B/c/FdFind_OutColor.c" "src/FdFind/OutColor.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_OutColor.c" -o "$B/o/FdFind_OutColor.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/OutRender.olean" -c "$B/c/FdFind_OutRender.c" "src/FdFind/OutRender.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_OutRender.c" -o "$B/o/FdFind_OutRender.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Help.olean" -c "$B/c/FdFind_Help.c" "src/FdFind/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Help.c" -o "$B/o/FdFind_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Cli.olean" -c "$B/c/FdFind_Cli.c" "src/FdFind/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Cli.c" -o "$B/o/FdFind_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/OutCommand.olean" -c "$B/c/FdFind_OutCommand.c" "src/FdFind/OutCommand.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_OutCommand.c" -o "$B/o/FdFind_OutCommand.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Output.olean" -c "$B/c/FdFind_Output.c" "src/FdFind/Output.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Output.c" -o "$B/o/FdFind_Output.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Ui.olean" -c "$B/c/FdFind_Ui.c" "src/FdFind/Ui.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Ui.c" -o "$B/o/FdFind_Ui.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/MetaFilter.olean" -c "$B/c/FdFind_MetaFilter.c" "src/FdFind/MetaFilter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_MetaFilter.c" -o "$B/o/FdFind_MetaFilter.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Meta.olean" -c "$B/c/FdFind_Meta.c" "src/FdFind/Meta.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Meta.c" -o "$B/o/FdFind_Meta.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Completion.olean" -c "$B/c/FdFind_Completion.c" "src/FdFind/Completion.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Completion.c" -o "$B/o/FdFind_Completion.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Walk.olean" -c "$B/c/FdFind_Walk.c" "src/FdFind/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Walk.c" -o "$B/o/FdFind_Walk.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Engine.olean" -c "$B/c/FdFind_Engine.c" "src/FdFind/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Engine.c" -o "$B/o/FdFind_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/FdFind/Main.olean" -c "$B/c/FdFind_Main.c" "src/FdFind/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/FdFind_Main.c" -o "$B/o/FdFind_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/FdFind_Types.o" \
  "$B/o/FdFind_CliOptions.o" \
  "$B/o/FdFind_Unicode.o" \
  "$B/o/FdFind_CharSets.o" \
  "$B/o/FdFind_RxMachine.o" \
  "$B/o/FdFind_PatternInput.o" \
  "$B/o/FdFind_RegexAtom.o" \
  "$B/o/FdFind_RegexClass.o" \
  "$B/o/FdFind_Regex.o" \
  "$B/o/FdFind_Glob.o" \
  "$B/o/FdFind_Pattern.o" \
  "$B/o/FdFind_IgnoreRules.o" \
  "$B/o/FdFind_Ignore.o" \
  "$B/o/FdFind_CliDiag.o" \
  "$B/o/FdFind_CliActions.o" \
  "$B/o/FdFind_OutProc.o" \
  "$B/o/FdFind_OutWriter.o" \
  "$B/o/FdFind_OutExec.o" \
  "$B/o/FdFind_Flow.o" \
  "$B/o/FdFind_Runtime.o" \
  "$B/o/FdFind_MetaTime.o" \
  "$B/o/FdFind_MetaZone.o" \
  "$B/o/FdFind_OutTemplate.o" \
  "$B/o/FdFind_OutColor.o" \
  "$B/o/FdFind_OutRender.o" \
  "$B/o/FdFind_Help.o" \
  "$B/o/FdFind_Cli.o" \
  "$B/o/FdFind_OutCommand.o" \
  "$B/o/FdFind_Output.o" \
  "$B/o/FdFind_Ui.o" \
  "$B/o/FdFind_MetaFilter.o" \
  "$B/o/FdFind_Meta.o" \
  "$B/o/FdFind_Completion.o" \
  "$B/o/FdFind_Walk.o" \
  "$B/o/FdFind_Engine.o" \
  "$B/o/FdFind_Main.o" \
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
