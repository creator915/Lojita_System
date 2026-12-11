#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Scc"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Types.olean" -c "$B/c/Scc_Types.c" "src/Scc/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Types.c" -o "$B/o/Scc_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Driver.olean" -c "$B/c/Scc_Driver.c" "src/Scc/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Driver.c" -o "$B/o/Scc_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/FmtNum.olean" -c "$B/c/Scc_FmtNum.c" "src/Scc/FmtNum.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_FmtNum.c" -o "$B/o/Scc_FmtNum.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Lexicon.olean" -c "$B/c/Scc_Lexicon.c" "src/Scc/Lexicon.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Lexicon.c" -o "$B/o/Scc_Lexicon.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Lexer.olean" -c "$B/c/Scc_Lexer.c" "src/Scc/Lexer.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Lexer.c" -o "$B/o/Scc_Lexer.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Count.olean" -c "$B/c/Scc_Count.c" "src/Scc/Count.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Count.c" -o "$B/o/Scc_Count.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/NumFmt.olean" -c "$B/c/Scc_NumFmt.c" "src/Scc/NumFmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_NumFmt.c" -o "$B/o/Scc_NumFmt.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/FmtCost.olean" -c "$B/c/Scc_FmtCost.c" "src/Scc/FmtCost.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_FmtCost.c" -o "$B/o/Scc_FmtCost.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Formats.olean" -c "$B/c/Scc_Formats.c" "src/Scc/Formats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Formats.c" -o "$B/o/Scc_Formats.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Cli.olean" -c "$B/c/Scc_Cli.c" "src/Scc/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Cli.c" -o "$B/o/Scc_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Catalog.olean" -c "$B/c/Scc_Catalog.c" "src/Scc/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Catalog.c" -o "$B/o/Scc_Catalog.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Frontend.olean" -c "$B/c/Scc_Frontend.c" "src/Scc/Frontend.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Frontend.c" -o "$B/o/Scc_Frontend.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Process.olean" -c "$B/c/Scc_Process.c" "src/Scc/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Process.c" -o "$B/o/Scc_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/McpJson.olean" -c "$B/c/Scc_McpJson.c" "src/Scc/McpJson.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_McpJson.c" -o "$B/o/Scc_McpJson.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/McpReport.olean" -c "$B/c/Scc_McpReport.c" "src/Scc/McpReport.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_McpReport.c" -o "$B/o/Scc_McpReport.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Cost.olean" -c "$B/c/Scc_Cost.c" "src/Scc/Cost.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Cost.c" -o "$B/o/Scc_Cost.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Table.olean" -c "$B/c/Scc_Table.c" "src/Scc/Table.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Table.c" -o "$B/o/Scc_Table.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/DetectHints.olean" -c "$B/c/Scc_DetectHints.c" "src/Scc/DetectHints.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_DetectHints.c" -o "$B/o/Scc_DetectHints.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/WalkPattern.olean" -c "$B/c/Scc_WalkPattern.c" "src/Scc/WalkPattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_WalkPattern.c" -o "$B/o/Scc_WalkPattern.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/WalkRules.olean" -c "$B/c/Scc_WalkRules.c" "src/Scc/WalkRules.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_WalkRules.c" -o "$B/o/Scc_WalkRules.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Reporting.olean" -c "$B/c/Scc_Reporting.c" "src/Scc/Reporting.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Reporting.c" -o "$B/o/Scc_Reporting.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Walk.olean" -c "$B/c/Scc_Walk.c" "src/Scc/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Walk.c" -o "$B/o/Scc_Walk.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/DetectNames.olean" -c "$B/c/Scc_DetectNames.c" "src/Scc/DetectNames.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_DetectNames.c" -o "$B/o/Scc_DetectNames.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Engine.olean" -c "$B/c/Scc_Engine.c" "src/Scc/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Engine.c" -o "$B/o/Scc_Engine.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/McpProtocol.olean" -c "$B/c/Scc_McpProtocol.c" "src/Scc/McpProtocol.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_McpProtocol.c" -o "$B/o/Scc_McpProtocol.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Detect.olean" -c "$B/c/Scc_Detect.c" "src/Scc/Detect.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Detect.c" -o "$B/o/Scc_Detect.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Mcp.olean" -c "$B/c/Scc_Mcp.c" "src/Scc/Mcp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Mcp.c" -o "$B/o/Scc_Mcp.o"
"$TC/bin/lean" -R src -o "$B/lean/Scc/Main.olean" -c "$B/c/Scc_Main.c" "src/Scc/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Scc_Main.c" -o "$B/o/Scc_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Scc_Types.o" \
  "$B/o/Scc_Driver.o" \
  "$B/o/Scc_FmtNum.o" \
  "$B/o/Scc_Lexicon.o" \
  "$B/o/Scc_Lexer.o" \
  "$B/o/Scc_Count.o" \
  "$B/o/Scc_NumFmt.o" \
  "$B/o/Scc_FmtCost.o" \
  "$B/o/Scc_Formats.o" \
  "$B/o/Scc_Cli.o" \
  "$B/o/Scc_Catalog.o" \
  "$B/o/Scc_Frontend.o" \
  "$B/o/Scc_Process.o" \
  "$B/o/Scc_McpJson.o" \
  "$B/o/Scc_McpReport.o" \
  "$B/o/Scc_Cost.o" \
  "$B/o/Scc_Table.o" \
  "$B/o/Scc_DetectHints.o" \
  "$B/o/Scc_WalkPattern.o" \
  "$B/o/Scc_WalkRules.o" \
  "$B/o/Scc_Reporting.o" \
  "$B/o/Scc_Walk.o" \
  "$B/o/Scc_DetectNames.o" \
  "$B/o/Scc_Engine.o" \
  "$B/o/Scc_McpProtocol.o" \
  "$B/o/Scc_Detect.o" \
  "$B/o/Scc_Mcp.o" \
  "$B/o/Scc_Main.o" \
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
