#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Argc"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Types.olean" -c "$B/c/Argc_Types.c" "src/Argc/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Types.c" -o "$B/o/Argc_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/EvalBase.olean" -c "$B/c/Argc_EvalBase.c" "src/Argc/EvalBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_EvalBase.c" -o "$B/o/Argc_EvalBase.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Process.olean" -c "$B/c/Argc_Process.c" "src/Argc/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Process.c" -o "$B/o/Argc_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Actions.olean" -c "$B/c/Argc_Actions.c" "src/Argc/Actions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Actions.c" -o "$B/o/Argc_Actions.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Words.olean" -c "$B/c/Argc_Words.c" "src/Argc/Words.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Words.c" -o "$B/o/Argc_Words.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/ParserParam.olean" -c "$B/c/Argc_ParserParam.c" "src/Argc/ParserParam.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_ParserParam.c" -o "$B/o/Argc_ParserParam.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Parser.olean" -c "$B/c/Argc_Parser.c" "src/Argc/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Parser.c" -o "$B/o/Argc_Parser.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Display.olean" -c "$B/c/Argc_Display.c" "src/Argc/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Display.c" -o "$B/o/Argc_Display.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Wrap.olean" -c "$B/c/Argc_Wrap.c" "src/Argc/Wrap.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Wrap.c" -o "$B/o/Argc_Wrap.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/BuildParam.olean" -c "$B/c/Argc_BuildParam.c" "src/Argc/BuildParam.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_BuildParam.c" -o "$B/o/Argc_BuildParam.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/BuildTemplates.olean" -c "$B/c/Argc_BuildTemplates.c" "src/Argc/BuildTemplates.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_BuildTemplates.c" -o "$B/o/Argc_BuildTemplates.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/BuildCommand.olean" -c "$B/c/Argc_BuildCommand.c" "src/Argc/BuildCommand.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_BuildCommand.c" -o "$B/o/Argc_BuildCommand.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Build.olean" -c "$B/c/Argc_Build.c" "src/Argc/Build.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Build.c" -o "$B/o/Argc_Build.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Completions.olean" -c "$B/c/Argc_Completions.c" "src/Argc/Completions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Completions.c" -o "$B/o/Argc_Completions.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Front.olean" -c "$B/c/Argc_Front.c" "src/Argc/Front.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Front.c" -o "$B/o/Argc_Front.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/EvalScan.olean" -c "$B/c/Argc_EvalScan.c" "src/Argc/EvalScan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_EvalScan.c" -o "$B/o/Argc_EvalScan.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/EvalBind.olean" -c "$B/c/Argc_EvalBind.c" "src/Argc/EvalBind.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_EvalBind.c" -o "$B/o/Argc_EvalBind.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Eval.olean" -c "$B/c/Argc_Eval.c" "src/Argc/Eval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Eval.c" -o "$B/o/Argc_Eval.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Runner.olean" -c "$B/c/Argc_Runner.c" "src/Argc/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Runner.c" -o "$B/o/Argc_Runner.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Compgen.olean" -c "$B/c/Argc_Compgen.c" "src/Argc/Compgen.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Compgen.c" -o "$B/o/Argc_Compgen.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Callback.olean" -c "$B/c/Argc_Callback.c" "src/Argc/Callback.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Callback.c" -o "$B/o/Argc_Callback.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Store.olean" -c "$B/c/Argc_Store.c" "src/Argc/Store.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Store.c" -o "$B/o/Argc_Store.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Man.olean" -c "$B/c/Argc_Man.c" "src/Argc/Man.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Man.c" -o "$B/o/Argc_Man.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Session.olean" -c "$B/c/Argc_Session.c" "src/Argc/Session.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Session.c" -o "$B/o/Argc_Session.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/ScriptCLI.olean" -c "$B/c/Argc_ScriptCLI.c" "src/Argc/ScriptCLI.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_ScriptCLI.c" -o "$B/o/Argc_ScriptCLI.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/CompleteCLI.olean" -c "$B/c/Argc_CompleteCLI.c" "src/Argc/CompleteCLI.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_CompleteCLI.c" -o "$B/o/Argc_CompleteCLI.o"
"$TC/bin/lean" -R src -o "$B/lean/Argc/Main.olean" -c "$B/c/Argc_Main.c" "src/Argc/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Argc_Main.c" -o "$B/o/Argc_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Argc_Types.o" \
  "$B/o/Argc_EvalBase.o" \
  "$B/o/Argc_Process.o" \
  "$B/o/Argc_Actions.o" \
  "$B/o/Argc_Words.o" \
  "$B/o/Argc_ParserParam.o" \
  "$B/o/Argc_Parser.o" \
  "$B/o/Argc_Display.o" \
  "$B/o/Argc_Wrap.o" \
  "$B/o/Argc_BuildParam.o" \
  "$B/o/Argc_BuildTemplates.o" \
  "$B/o/Argc_BuildCommand.o" \
  "$B/o/Argc_Build.o" \
  "$B/o/Argc_Completions.o" \
  "$B/o/Argc_Front.o" \
  "$B/o/Argc_EvalScan.o" \
  "$B/o/Argc_EvalBind.o" \
  "$B/o/Argc_Eval.o" \
  "$B/o/Argc_Runner.o" \
  "$B/o/Argc_Compgen.o" \
  "$B/o/Argc_Callback.o" \
  "$B/o/Argc_Store.o" \
  "$B/o/Argc_Man.o" \
  "$B/o/Argc_Session.o" \
  "$B/o/Argc_ScriptCLI.o" \
  "$B/o/Argc_CompleteCLI.o" \
  "$B/o/Argc_Main.o" \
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
