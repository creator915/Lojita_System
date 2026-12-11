#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ag"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Decimals.olean" -c "$B/c/Ag_Decimals.c" "src/Ag/Decimals.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Decimals.c" -o "$B/o/Ag_Decimals.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Types.olean" -c "$B/c/Ag_Types.c" "src/Ag/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Types.c" -o "$B/o/Ag_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/ExprLex.olean" -c "$B/c/Ag_ExprLex.c" "src/Ag/ExprLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_ExprLex.c" -o "$B/o/Ag_ExprLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RecordJson.olean" -c "$B/c/Ag_RecordJson.c" "src/Ag/RecordJson.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RecordJson.c" -o "$B/o/Ag_RecordJson.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Query.olean" -c "$B/c/Ag_Query.c" "src/Ag/Query.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Query.c" -o "$B/o/Ag_Query.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/AggDate.olean" -c "$B/c/Ag_AggDate.c" "src/Ag/AggDate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_AggDate.c" -o "$B/o/Ag_AggDate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexBase.olean" -c "$B/c/Ag_RegexBase.c" "src/Ag/RegexBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexBase.c" -o "$B/o/Ag_RegexBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RecordText.olean" -c "$B/c/Ag_RecordText.c" "src/Ag/RecordText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RecordText.c" -o "$B/o/Ag_RecordText.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RecordSyntax.olean" -c "$B/c/Ag_RecordSyntax.c" "src/Ag/RecordSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RecordSyntax.c" -o "$B/o/Ag_RecordSyntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Record.olean" -c "$B/c/Ag_Record.c" "src/Ag/Record.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Record.c" -o "$B/o/Ag_Record.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/ExprDate.olean" -c "$B/c/Ag_ExprDate.c" "src/Ag/ExprDate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_ExprDate.c" -o "$B/o/Ag_ExprDate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/ExprOps.olean" -c "$B/c/Ag_ExprOps.c" "src/Ag/ExprOps.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_ExprOps.c" -o "$B/o/Ag_ExprOps.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexMachine.olean" -c "$B/c/Ag_RegexMachine.c" "src/Ag/RegexMachine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexMachine.c" -o "$B/o/Ag_RegexMachine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RenderNum.olean" -c "$B/c/Ag_RenderNum.c" "src/Ag/RenderNum.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RenderNum.c" -o "$B/o/Ag_RenderNum.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RenderValue.olean" -c "$B/c/Ag_RenderValue.c" "src/Ag/RenderValue.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RenderValue.c" -o "$B/o/Ag_RenderValue.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Options.olean" -c "$B/c/Ag_Options.c" "src/Ag/Options.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Options.c" -o "$B/o/Ag_Options.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/System.olean" -c "$B/c/Ag_System.c" "src/Ag/System.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_System.c" -o "$B/o/Ag_System.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Style.olean" -c "$B/c/Ag_Style.c" "src/Ag/Style.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Style.c" -o "$B/o/Ag_Style.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Engine.olean" -c "$B/c/Ag_Engine.c" "src/Ag/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Engine.c" -o "$B/o/Ag_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Runtime.olean" -c "$B/c/Ag_Runtime.c" "src/Ag/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Runtime.c" -o "$B/o/Ag_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RenderFormat.olean" -c "$B/c/Ag_RenderFormat.c" "src/Ag/RenderFormat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RenderFormat.c" -o "$B/o/Ag_RenderFormat.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Render.olean" -c "$B/c/Ag_Render.c" "src/Ag/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Render.c" -o "$B/o/Ag_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/ExprFns.olean" -c "$B/c/Ag_ExprFns.c" "src/Ag/ExprFns.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_ExprFns.c" -o "$B/o/Ag_ExprFns.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexLex.olean" -c "$B/c/Ag_RegexLex.c" "src/Ag/RegexLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexLex.c" -o "$B/o/Ag_RegexLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexParse.olean" -c "$B/c/Ag_RegexParse.c" "src/Ag/RegexParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexParse.c" -o "$B/o/Ag_RegexParse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/AggOrder.olean" -c "$B/c/Ag_AggOrder.c" "src/Ag/AggOrder.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_AggOrder.c" -o "$B/o/Ag_AggOrder.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/AggData.olean" -c "$B/c/Ag_AggData.c" "src/Ag/AggData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_AggData.c" -o "$B/o/Ag_AggData.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/AliasText.olean" -c "$B/c/Ag_AliasText.c" "src/Ag/AliasText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_AliasText.c" -o "$B/o/Ag_AliasText.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/AggSyntax.olean" -c "$B/c/Ag_AggSyntax.c" "src/Ag/AggSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_AggSyntax.c" -o "$B/o/Ag_AggSyntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Filter.olean" -c "$B/c/Ag_Filter.c" "src/Ag/Filter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Filter.c" -o "$B/o/Ag_Filter.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Aggregate.olean" -c "$B/c/Ag_Aggregate.c" "src/Ag/Aggregate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Aggregate.c" -o "$B/o/Ag_Aggregate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Regex.olean" -c "$B/c/Ag_Regex.c" "src/Ag/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Regex.c" -o "$B/o/Ag_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Alias.olean" -c "$B/c/Ag_Alias.c" "src/Ag/Alias.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Alias.c" -o "$B/o/Ag_Alias.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Terminal.olean" -c "$B/c/Ag_Terminal.c" "src/Ag/Terminal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Terminal.c" -o "$B/o/Ag_Terminal.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Expr.olean" -c "$B/c/Ag_Expr.c" "src/Ag/Expr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Expr.c" -o "$B/o/Ag_Expr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Main.olean" -c "$B/c/Ag_Main.c" "src/Ag/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Main.c" -o "$B/o/Ag_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ag_Decimals.o" \
  "$B/o/Ag_Types.o" \
  "$B/o/Ag_ExprLex.o" \
  "$B/o/Ag_RecordJson.o" \
  "$B/o/Ag_Query.o" \
  "$B/o/Ag_AggDate.o" \
  "$B/o/Ag_RegexBase.o" \
  "$B/o/Ag_RecordText.o" \
  "$B/o/Ag_RecordSyntax.o" \
  "$B/o/Ag_Record.o" \
  "$B/o/Ag_ExprDate.o" \
  "$B/o/Ag_ExprOps.o" \
  "$B/o/Ag_RegexMachine.o" \
  "$B/o/Ag_RenderNum.o" \
  "$B/o/Ag_RenderValue.o" \
  "$B/o/Ag_Options.o" \
  "$B/o/Ag_System.o" \
  "$B/o/Ag_Style.o" \
  "$B/o/Ag_Engine.o" \
  "$B/o/Ag_Runtime.o" \
  "$B/o/Ag_RenderFormat.o" \
  "$B/o/Ag_Render.o" \
  "$B/o/Ag_ExprFns.o" \
  "$B/o/Ag_RegexLex.o" \
  "$B/o/Ag_RegexParse.o" \
  "$B/o/Ag_AggOrder.o" \
  "$B/o/Ag_AggData.o" \
  "$B/o/Ag_AliasText.o" \
  "$B/o/Ag_AggSyntax.o" \
  "$B/o/Ag_Filter.o" \
  "$B/o/Ag_Aggregate.o" \
  "$B/o/Ag_Regex.o" \
  "$B/o/Ag_Alias.o" \
  "$B/o/Ag_Terminal.o" \
  "$B/o/Ag_Expr.o" \
  "$B/o/Ag_Main.o" \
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
