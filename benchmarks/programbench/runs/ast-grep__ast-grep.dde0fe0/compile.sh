#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ag"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Yaml.olean" -c "$B/c/Ag_Yaml.c" "src/Ag/Yaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Yaml.c" -o "$B/o/Ag_Yaml.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RuleSchema.olean" -c "$B/c/Ag_RuleSchema.c" "src/Ag/RuleSchema.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RuleSchema.c" -o "$B/o/Ag_RuleSchema.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Types.olean" -c "$B/c/Ag_Types.c" "src/Ag/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Types.c" -o "$B/o/Ag_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Session.olean" -c "$B/c/Ag_Session.c" "src/Ag/Session.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Session.c" -o "$B/o/Ag_Session.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherYaml.olean" -c "$B/c/Ag_OtherYaml.c" "src/Ag/OtherYaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherYaml.c" -o "$B/o/Ag_OtherYaml.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherLsp.olean" -c "$B/c/Ag_OtherLsp.c" "src/Ag/OtherLsp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherLsp.c" -o "$B/o/Ag_OtherLsp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/LspStream.olean" -c "$B/c/Ag_LspStream.c" "src/Ag/LspStream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_LspStream.c" -o "$B/o/Ag_LspStream.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Glob.olean" -c "$B/c/Ag_Glob.c" "src/Ag/Glob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Glob.c" -o "$B/o/Ag_Glob.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Lang.olean" -c "$B/c/Ag_Lang.c" "src/Ag/Lang.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Lang.c" -o "$B/o/Ag_Lang.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Files.olean" -c "$B/c/Ag_Files.c" "src/Ag/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Files.c" -o "$B/o/Ag_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Kinds.olean" -c "$B/c/Ag_Kinds.c" "src/Ag/Kinds.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Kinds.c" -o "$B/o/Ag_Kinds.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RuleRegex.olean" -c "$B/c/Ag_RuleRegex.c" "src/Ag/RuleRegex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RuleRegex.c" -o "$B/o/Ag_RuleRegex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RuleCheck.olean" -c "$B/c/Ag_RuleCheck.c" "src/Ag/RuleCheck.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RuleCheck.c" -o "$B/o/Ag_RuleCheck.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Syntax.olean" -c "$B/c/Ag_Syntax.c" "src/Ag/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Syntax.c" -o "$B/o/Ag_Syntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Markup.olean" -c "$B/c/Ag_Markup.c" "src/Ag/Markup.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Markup.c" -o "$B/o/Ag_Markup.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Grammar.olean" -c "$B/c/Ag_Grammar.c" "src/Ag/Grammar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Grammar.c" -o "$B/o/Ag_Grammar.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/DataTree.olean" -c "$B/c/Ag_DataTree.c" "src/Ag/DataTree.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_DataTree.c" -o "$B/o/Ag_DataTree.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/YamlTree.olean" -c "$B/c/Ag_YamlTree.c" "src/Ag/YamlTree.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_YamlTree.c" -o "$B/o/Ag_YamlTree.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Formats.olean" -c "$B/c/Ag_Formats.c" "src/Ag/Formats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Formats.c" -o "$B/o/Ag_Formats.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Parse.olean" -c "$B/c/Ag_Parse.c" "src/Ag/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Parse.c" -o "$B/o/Ag_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Matcher.olean" -c "$B/c/Ag_Matcher.c" "src/Ag/Matcher.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Matcher.c" -o "$B/o/Ag_Matcher.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Utility.olean" -c "$B/c/Ag_Utility.c" "src/Ag/Utility.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Utility.c" -o "$B/o/Ag_Utility.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Project.olean" -c "$B/c/Ag_Project.c" "src/Ag/Project.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Project.c" -o "$B/o/Ag_Project.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Regions.olean" -c "$B/c/Ag_Regions.c" "src/Ag/Regions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Regions.c" -o "$B/o/Ag_Regions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Engine.olean" -c "$B/c/Ag_Engine.c" "src/Ag/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Engine.c" -o "$B/o/Ag_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Driver.olean" -c "$B/c/Ag_Driver.c" "src/Ag/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Driver.c" -o "$B/o/Ag_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/DebugTree.olean" -c "$B/c/Ag_DebugTree.c" "src/Ag/DebugTree.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_DebugTree.c" -o "$B/o/Ag_DebugTree.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/DebugExpr.olean" -c "$B/c/Ag_DebugExpr.c" "src/Ag/DebugExpr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_DebugExpr.c" -o "$B/o/Ag_DebugExpr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/DebugStmt.olean" -c "$B/c/Ag_DebugStmt.c" "src/Ag/DebugStmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_DebugStmt.c" -o "$B/o/Ag_DebugStmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/DebugData.olean" -c "$B/c/Ag_DebugData.c" "src/Ag/DebugData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_DebugData.c" -o "$B/o/Ag_DebugData.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/CliHelp.olean" -c "$B/c/Ag_CliHelp.c" "src/Ag/CliHelp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_CliHelp.c" -o "$B/o/Ag_CliHelp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RenderBase.olean" -c "$B/c/Ag_RenderBase.c" "src/Ag/RenderBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RenderBase.c" -o "$B/o/Ag_RenderBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RenderJson.olean" -c "$B/c/Ag_RenderJson.c" "src/Ag/RenderJson.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RenderJson.c" -o "$B/o/Ag_RenderJson.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RuleMatch.olean" -c "$B/c/Ag_RuleMatch.c" "src/Ag/RuleMatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RuleMatch.c" -o "$B/o/Ag_RuleMatch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RuleEdit.olean" -c "$B/c/Ag_RuleEdit.c" "src/Ag/RuleEdit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RuleEdit.c" -o "$B/o/Ag_RuleEdit.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Rules.olean" -c "$B/c/Ag_Rules.c" "src/Ag/Rules.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Rules.c" -o "$B/o/Ag_Rules.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherMatch.olean" -c "$B/c/Ag_OtherMatch.c" "src/Ag/OtherMatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherMatch.c" -o "$B/o/Ag_OtherMatch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Complete.olean" -c "$B/c/Ag_Complete.c" "src/Ag/Complete.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Complete.c" -o "$B/o/Ag_Complete.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherBase.olean" -c "$B/c/Ag_OtherBase.c" "src/Ag/OtherBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherBase.c" -o "$B/o/Ag_OtherBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherNew.olean" -c "$B/c/Ag_OtherNew.c" "src/Ag/OtherNew.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherNew.c" -o "$B/o/Ag_OtherNew.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherSnapshot.olean" -c "$B/c/Ag_OtherSnapshot.c" "src/Ag/OtherSnapshot.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherSnapshot.c" -o "$B/o/Ag_OtherSnapshot.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherCases.olean" -c "$B/c/Ag_OtherCases.c" "src/Ag/OtherCases.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherCases.c" -o "$B/o/Ag_OtherCases.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/OtherTest.olean" -c "$B/c/Ag_OtherTest.c" "src/Ag/OtherTest.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_OtherTest.c" -o "$B/o/Ag_OtherTest.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Other.olean" -c "$B/c/Ag_Other.c" "src/Ag/Other.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Other.c" -o "$B/o/Ag_Other.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RenderDiff.olean" -c "$B/c/Ag_RenderDiff.c" "src/Ag/RenderDiff.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RenderDiff.c" -o "$B/o/Ag_RenderDiff.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RenderDiag.olean" -c "$B/c/Ag_RenderDiag.c" "src/Ag/RenderDiag.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RenderDiag.c" -o "$B/o/Ag_RenderDiag.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Render.olean" -c "$B/c/Ag_Render.c" "src/Ag/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Render.c" -o "$B/o/Ag_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Debug.olean" -c "$B/c/Ag_Debug.c" "src/Ag/Debug.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Debug.c" -o "$B/o/Ag_Debug.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/CliRegex.olean" -c "$B/c/Ag_CliRegex.c" "src/Ag/CliRegex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_CliRegex.c" -o "$B/o/Ag_CliRegex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/CliSpec.olean" -c "$B/c/Ag_CliSpec.c" "src/Ag/CliSpec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_CliSpec.c" -o "$B/o/Ag_CliSpec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/CliErrors.olean" -c "$B/c/Ag_CliErrors.c" "src/Ag/CliErrors.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_CliErrors.c" -o "$B/o/Ag_CliErrors.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Cli.olean" -c "$B/c/Ag_Cli.c" "src/Ag/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Cli.c" -o "$B/o/Ag_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Main.olean" -c "$B/c/Ag_Main.c" "src/Ag/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Main.c" -o "$B/o/Ag_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ag_Yaml.o" \
  "$B/o/Ag_RuleSchema.o" \
  "$B/o/Ag_Types.o" \
  "$B/o/Ag_Session.o" \
  "$B/o/Ag_OtherYaml.o" \
  "$B/o/Ag_OtherLsp.o" \
  "$B/o/Ag_LspStream.o" \
  "$B/o/Ag_Glob.o" \
  "$B/o/Ag_Lang.o" \
  "$B/o/Ag_Files.o" \
  "$B/o/Ag_Kinds.o" \
  "$B/o/Ag_RuleRegex.o" \
  "$B/o/Ag_RuleCheck.o" \
  "$B/o/Ag_Syntax.o" \
  "$B/o/Ag_Markup.o" \
  "$B/o/Ag_Grammar.o" \
  "$B/o/Ag_DataTree.o" \
  "$B/o/Ag_YamlTree.o" \
  "$B/o/Ag_Formats.o" \
  "$B/o/Ag_Parse.o" \
  "$B/o/Ag_Matcher.o" \
  "$B/o/Ag_Utility.o" \
  "$B/o/Ag_Project.o" \
  "$B/o/Ag_Regions.o" \
  "$B/o/Ag_Engine.o" \
  "$B/o/Ag_Driver.o" \
  "$B/o/Ag_DebugTree.o" \
  "$B/o/Ag_DebugExpr.o" \
  "$B/o/Ag_DebugStmt.o" \
  "$B/o/Ag_DebugData.o" \
  "$B/o/Ag_CliHelp.o" \
  "$B/o/Ag_RenderBase.o" \
  "$B/o/Ag_RenderJson.o" \
  "$B/o/Ag_RuleMatch.o" \
  "$B/o/Ag_RuleEdit.o" \
  "$B/o/Ag_Rules.o" \
  "$B/o/Ag_OtherMatch.o" \
  "$B/o/Ag_Complete.o" \
  "$B/o/Ag_OtherBase.o" \
  "$B/o/Ag_OtherNew.o" \
  "$B/o/Ag_OtherSnapshot.o" \
  "$B/o/Ag_OtherCases.o" \
  "$B/o/Ag_OtherTest.o" \
  "$B/o/Ag_Other.o" \
  "$B/o/Ag_RenderDiff.o" \
  "$B/o/Ag_RenderDiag.o" \
  "$B/o/Ag_Render.o" \
  "$B/o/Ag_Debug.o" \
  "$B/o/Ag_CliRegex.o" \
  "$B/o/Ag_CliSpec.o" \
  "$B/o/Ag_CliErrors.o" \
  "$B/o/Ag_Cli.o" \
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
