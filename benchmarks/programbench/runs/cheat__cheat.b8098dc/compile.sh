#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Cheat"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Types.olean" -c "$B/c/Cheat_Types.c" "src/Cheat/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Types.c" -o "$B/o/Cheat_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Encoding.olean" -c "$B/c/Cheat_Encoding.c" "src/Cheat/Encoding.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Encoding.c" -o "$B/o/Cheat_Encoding.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ConfigFlow.olean" -c "$B/c/Cheat_ConfigFlow.c" "src/Cheat/ConfigFlow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ConfigFlow.c" -o "$B/o/Cheat_ConfigFlow.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ConfigYaml.olean" -c "$B/c/Cheat_ConfigYaml.c" "src/Cheat/ConfigYaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ConfigYaml.c" -o "$B/o/Cheat_ConfigYaml.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ConfigDecode.olean" -c "$B/c/Cheat_ConfigDecode.c" "src/Cheat/ConfigDecode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ConfigDecode.c" -o "$B/o/Cheat_ConfigDecode.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ConfigInit.olean" -c "$B/c/Cheat_ConfigInit.c" "src/Cheat/ConfigInit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ConfigInit.c" -o "$B/o/Cheat_ConfigInit.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ConfigInstall.olean" -c "$B/c/Cheat_ConfigInstall.c" "src/Cheat/ConfigInstall.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ConfigInstall.c" -o "$B/o/Cheat_ConfigInstall.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ConfigIO.olean" -c "$B/c/Cheat_ConfigIO.c" "src/Cheat/ConfigIO.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ConfigIO.c" -o "$B/o/Cheat_ConfigIO.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ModifyProc.olean" -c "$B/c/Cheat_ModifyProc.c" "src/Cheat/ModifyProc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ModifyProc.c" -o "$B/o/Cheat_ModifyProc.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/HttpReply.olean" -c "$B/c/Cheat_HttpReply.c" "src/Cheat/HttpReply.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_HttpReply.c" -o "$B/o/Cheat_HttpReply.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ModifyHttp.olean" -c "$B/c/Cheat_ModifyHttp.c" "src/Cheat/ModifyHttp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ModifyHttp.c" -o "$B/o/Cheat_ModifyHttp.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Regex.olean" -c "$B/c/Cheat_Regex.c" "src/Cheat/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Regex.c" -o "$B/o/Cheat_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Unicode.olean" -c "$B/c/Cheat_Unicode.c" "src/Cheat/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Unicode.c" -o "$B/o/Cheat_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/PatternChar.olean" -c "$B/c/Cheat_PatternChar.c" "src/Cheat/PatternChar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_PatternChar.c" -o "$B/o/Cheat_PatternChar.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Pattern.olean" -c "$B/c/Cheat_Pattern.c" "src/Cheat/Pattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Pattern.c" -o "$B/o/Cheat_Pattern.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Query.olean" -c "$B/c/Cheat_Query.c" "src/Cheat/Query.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Query.c" -o "$B/o/Cheat_Query.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/GitNative.olean" -c "$B/c/Cheat_GitNative.c" "src/Cheat/GitNative.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_GitNative.c" -o "$B/o/Cheat_GitNative.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ModifyGit.olean" -c "$B/c/Cheat_ModifyGit.c" "src/Cheat/ModifyGit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ModifyGit.c" -o "$B/o/Cheat_ModifyGit.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Modify.olean" -c "$B/c/Cheat_Modify.c" "src/Cheat/Modify.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Modify.c" -o "$B/o/Cheat_Modify.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ColorStyle.olean" -c "$B/c/Cheat_ColorStyle.c" "src/Cheat/ColorStyle.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ColorStyle.c" -o "$B/o/Cheat_ColorStyle.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/ColorLex.olean" -c "$B/c/Cheat_ColorLex.c" "src/Cheat/ColorLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_ColorLex.c" -o "$B/o/Cheat_ColorLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Color.olean" -c "$B/c/Cheat_Color.c" "src/Cheat/Color.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Color.c" -o "$B/o/Cheat_Color.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Static.olean" -c "$B/c/Cheat_Static.c" "src/Cheat/Static.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Static.c" -o "$B/o/Cheat_Static.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Args.olean" -c "$B/c/Cheat_Args.c" "src/Cheat/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Args.c" -o "$B/o/Cheat_Args.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Render.olean" -c "$B/c/Cheat_Render.c" "src/Cheat/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Render.c" -o "$B/o/Cheat_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Cli.olean" -c "$B/c/Cheat_Cli.c" "src/Cheat/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Cli.c" -o "$B/o/Cheat_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Complete.olean" -c "$B/c/Cheat_Complete.c" "src/Cheat/Complete.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Complete.c" -o "$B/o/Cheat_Complete.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/SheetYaml.olean" -c "$B/c/Cheat_SheetYaml.c" "src/Cheat/SheetYaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_SheetYaml.c" -o "$B/o/Cheat_SheetYaml.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Frontmatter.olean" -c "$B/c/Cheat_Frontmatter.c" "src/Cheat/Frontmatter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Frontmatter.c" -o "$B/o/Cheat_Frontmatter.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Pager.olean" -c "$B/c/Cheat_Pager.c" "src/Cheat/Pager.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Pager.c" -o "$B/o/Cheat_Pager.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Commands.olean" -c "$B/c/Cheat_Commands.c" "src/Cheat/Commands.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Commands.c" -o "$B/o/Cheat_Commands.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Scan.olean" -c "$B/c/Cheat_Scan.c" "src/Cheat/Scan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Scan.c" -o "$B/o/Cheat_Scan.o"
"$TC/bin/lean" -R src -o "$B/lean/Cheat/Main.olean" -c "$B/c/Cheat_Main.c" "src/Cheat/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Cheat_Main.c" -o "$B/o/Cheat_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Cheat_Types.o" \
  "$B/o/Cheat_Encoding.o" \
  "$B/o/Cheat_ConfigFlow.o" \
  "$B/o/Cheat_ConfigYaml.o" \
  "$B/o/Cheat_ConfigDecode.o" \
  "$B/o/Cheat_ConfigInit.o" \
  "$B/o/Cheat_ConfigInstall.o" \
  "$B/o/Cheat_ConfigIO.o" \
  "$B/o/Cheat_ModifyProc.o" \
  "$B/o/Cheat_HttpReply.o" \
  "$B/o/Cheat_ModifyHttp.o" \
  "$B/o/Cheat_Regex.o" \
  "$B/o/Cheat_Unicode.o" \
  "$B/o/Cheat_PatternChar.o" \
  "$B/o/Cheat_Pattern.o" \
  "$B/o/Cheat_Query.o" \
  "$B/o/Cheat_GitNative.o" \
  "$B/o/Cheat_ModifyGit.o" \
  "$B/o/Cheat_Modify.o" \
  "$B/o/Cheat_ColorStyle.o" \
  "$B/o/Cheat_ColorLex.o" \
  "$B/o/Cheat_Color.o" \
  "$B/o/Cheat_Static.o" \
  "$B/o/Cheat_Args.o" \
  "$B/o/Cheat_Render.o" \
  "$B/o/Cheat_Cli.o" \
  "$B/o/Cheat_Complete.o" \
  "$B/o/Cheat_SheetYaml.o" \
  "$B/o/Cheat_Frontmatter.o" \
  "$B/o/Cheat_Pager.o" \
  "$B/o/Cheat_Commands.o" \
  "$B/o/Cheat_Scan.o" \
  "$B/o/Cheat_Main.o" \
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
