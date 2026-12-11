#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Md"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Types.olean" -c "$B/c/Md_Types.c" "src/Md/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Types.c" -o "$B/o/Md_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/HtmlStack.olean" -c "$B/c/Md_HtmlStack.c" "src/Md/HtmlStack.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_HtmlStack.c" -o "$B/o/Md_HtmlStack.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Layout.olean" -c "$B/c/Md_Layout.c" "src/Md/Layout.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Layout.c" -o "$B/o/Md_Layout.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Block.olean" -c "$B/c/Md_Block.c" "src/Md/Block.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Block.c" -o "$B/o/Md_Block.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/InlineUrl.olean" -c "$B/c/Md_InlineUrl.c" "src/Md/InlineUrl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_InlineUrl.c" -o "$B/o/Md_InlineUrl.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Inline.olean" -c "$B/c/Md_Inline.c" "src/Md/Inline.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Inline.c" -o "$B/o/Md_Inline.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/EscapeCtx.olean" -c "$B/c/Md_EscapeCtx.c" "src/Md/EscapeCtx.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_EscapeCtx.c" -o "$B/o/Md_EscapeCtx.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Escape.olean" -c "$B/c/Md_Escape.c" "src/Md/Escape.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Escape.c" -o "$B/o/Md_Escape.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/TableDom.olean" -c "$B/c/Md_TableDom.c" "src/Md/TableDom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_TableDom.c" -o "$B/o/Md_TableDom.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/TableGrid.olean" -c "$B/c/Md_TableGrid.c" "src/Md/TableGrid.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_TableGrid.c" -o "$B/o/Md_TableGrid.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Table.olean" -c "$B/c/Md_Table.c" "src/Md/Table.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Table.c" -o "$B/o/Md_Table.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/SelectorModel.olean" -c "$B/c/Md_SelectorModel.c" "src/Md/SelectorModel.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_SelectorModel.c" -o "$B/o/Md_SelectorModel.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/SelectorLex.olean" -c "$B/c/Md_SelectorLex.c" "src/Md/SelectorLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_SelectorLex.c" -o "$B/o/Md_SelectorLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/SelectorRegex.olean" -c "$B/c/Md_SelectorRegex.c" "src/Md/SelectorRegex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_SelectorRegex.c" -o "$B/o/Md_SelectorRegex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/SelectorParse.olean" -c "$B/c/Md_SelectorParse.c" "src/Md/SelectorParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_SelectorParse.c" -o "$B/o/Md_SelectorParse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Selector.olean" -c "$B/c/Md_Selector.c" "src/Md/Selector.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Selector.c" -o "$B/o/Md_Selector.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Document.olean" -c "$B/c/Md_Document.c" "src/Md/Document.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Document.c" -o "$B/o/Md_Document.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/CliGlob.olean" -c "$B/c/Md_CliGlob.c" "src/Md/CliGlob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_CliGlob.c" -o "$B/o/Md_CliGlob.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/CliArgs.olean" -c "$B/c/Md_CliArgs.c" "src/Md/CliArgs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_CliArgs.c" -o "$B/o/Md_CliArgs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/NameHash.olean" -c "$B/c/Md_NameHash.c" "src/Md/NameHash.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_NameHash.c" -o "$B/o/Md_NameHash.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/CliFiles.olean" -c "$B/c/Md_CliFiles.c" "src/Md/CliFiles.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_CliFiles.c" -o "$B/o/Md_CliFiles.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/HtmlEntities.olean" -c "$B/c/Md_HtmlEntities.c" "src/Md/HtmlEntities.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_HtmlEntities.c" -o "$B/o/Md_HtmlEntities.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/HtmlLex.olean" -c "$B/c/Md_HtmlLex.c" "src/Md/HtmlLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_HtmlLex.c" -o "$B/o/Md_HtmlLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/HtmlBody.olean" -c "$B/c/Md_HtmlBody.c" "src/Md/HtmlBody.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_HtmlBody.c" -o "$B/o/Md_HtmlBody.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/HtmlModes.olean" -c "$B/c/Md_HtmlModes.c" "src/Md/HtmlModes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_HtmlModes.c" -o "$B/o/Md_HtmlModes.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Html.olean" -c "$B/c/Md_Html.c" "src/Md/Html.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Html.c" -o "$B/o/Md_Html.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Cli.olean" -c "$B/c/Md_Cli.c" "src/Md/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Cli.c" -o "$B/o/Md_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Md/Main.olean" -c "$B/c/Md_Main.c" "src/Md/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Md_Main.c" -o "$B/o/Md_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Md_Types.o" \
  "$B/o/Md_HtmlStack.o" \
  "$B/o/Md_Layout.o" \
  "$B/o/Md_Block.o" \
  "$B/o/Md_InlineUrl.o" \
  "$B/o/Md_Inline.o" \
  "$B/o/Md_EscapeCtx.o" \
  "$B/o/Md_Escape.o" \
  "$B/o/Md_TableDom.o" \
  "$B/o/Md_TableGrid.o" \
  "$B/o/Md_Table.o" \
  "$B/o/Md_SelectorModel.o" \
  "$B/o/Md_SelectorLex.o" \
  "$B/o/Md_SelectorRegex.o" \
  "$B/o/Md_SelectorParse.o" \
  "$B/o/Md_Selector.o" \
  "$B/o/Md_Document.o" \
  "$B/o/Md_CliGlob.o" \
  "$B/o/Md_CliArgs.o" \
  "$B/o/Md_NameHash.o" \
  "$B/o/Md_CliFiles.o" \
  "$B/o/Md_HtmlEntities.o" \
  "$B/o/Md_HtmlLex.o" \
  "$B/o/Md_HtmlBody.o" \
  "$B/o/Md_HtmlModes.o" \
  "$B/o/Md_Html.o" \
  "$B/o/Md_Cli.o" \
  "$B/o/Md_Main.o" \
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
