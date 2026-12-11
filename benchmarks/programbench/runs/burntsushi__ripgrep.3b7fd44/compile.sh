#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Rg"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Types.olean" -c "$B/c/Rg_Types.c" "src/Rg/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Types.c" -o "$B/o/Rg_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Unicode.olean" -c "$B/c/Rg_Unicode.c" "src/Rg/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Unicode.c" -o "$B/o/Rg_Unicode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexChar.olean" -c "$B/c/Rg_RegexChar.c" "src/Rg/RegexChar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexChar.c" -o "$B/o/Rg_RegexChar.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexAst.olean" -c "$B/c/Rg_RegexAst.c" "src/Rg/RegexAst.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexAst.c" -o "$B/o/Rg_RegexAst.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexInput.olean" -c "$B/c/Rg_RegexInput.c" "src/Rg/RegexInput.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexInput.c" -o "$B/o/Rg_RegexInput.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Width.olean" -c "$B/c/Rg_Width.c" "src/Rg/Width.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Width.c" -o "$B/o/Rg_Width.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Links.olean" -c "$B/c/Rg_Links.c" "src/Rg/Links.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Links.c" -o "$B/o/Rg_Links.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RenderLines.olean" -c "$B/c/Rg_RenderLines.c" "src/Rg/RenderLines.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RenderLines.c" -o "$B/o/Rg_RenderLines.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RenderFmt.olean" -c "$B/c/Rg_RenderFmt.c" "src/Rg/RenderFmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RenderFmt.c" -o "$B/o/Rg_RenderFmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/InputRules.olean" -c "$B/c/Rg_InputRules.c" "src/Rg/InputRules.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_InputRules.c" -o "$B/o/Rg_InputRules.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/InputProcess.olean" -c "$B/c/Rg_InputProcess.c" "src/Rg/InputProcess.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_InputProcess.c" -o "$B/o/Rg_InputProcess.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexLex.olean" -c "$B/c/Rg_RegexLex.c" "src/Rg/RegexLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexLex.c" -o "$B/o/Rg_RegexLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexClass.olean" -c "$B/c/Rg_RegexClass.c" "src/Rg/RegexClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexClass.c" -o "$B/o/Rg_RegexClass.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexParser.olean" -c "$B/c/Rg_RegexParser.c" "src/Rg/RegexParser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexParser.c" -o "$B/o/Rg_RegexParser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/PageBig.olean" -c "$B/c/Rg_PageBig.c" "src/Rg/PageBig.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_PageBig.c" -o "$B/o/Rg_PageBig.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/WalkCatalog.olean" -c "$B/c/Rg_WalkCatalog.c" "src/Rg/WalkCatalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_WalkCatalog.c" -o "$B/o/Rg_WalkCatalog.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Log.olean" -c "$B/c/Rg_Log.c" "src/Rg/Log.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Log.c" -o "$B/o/Rg_Log.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/WalkGlob.olean" -c "$B/c/Rg_WalkGlob.c" "src/Rg/WalkGlob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_WalkGlob.c" -o "$B/o/Rg_WalkGlob.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/WalkFilters.olean" -c "$B/c/Rg_WalkFilters.c" "src/Rg/WalkFilters.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_WalkFilters.c" -o "$B/o/Rg_WalkFilters.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/WalkIgnore.olean" -c "$B/c/Rg_WalkIgnore.c" "src/Rg/WalkIgnore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_WalkIgnore.c" -o "$B/o/Rg_WalkIgnore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Labels.olean" -c "$B/c/Rg_Labels.c" "src/Rg/Labels.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Labels.c" -o "$B/o/Rg_Labels.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/PageSj.olean" -c "$B/c/Rg_PageSj.c" "src/Rg/PageSj.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_PageSj.c" -o "$B/o/Rg_PageSj.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/PageJp.olean" -c "$B/c/Rg_PageJp.c" "src/Rg/PageJp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_PageJp.c" -o "$B/o/Rg_PageJp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/PageJpMore.olean" -c "$B/c/Rg_PageJpMore.c" "src/Rg/PageJpMore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_PageJpMore.c" -o "$B/o/Rg_PageJpMore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/PageCn.olean" -c "$B/c/Rg_PageCn.c" "src/Rg/PageCn.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_PageCn.c" -o "$B/o/Rg_PageCn.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/PageKr.olean" -c "$B/c/Rg_PageKr.c" "src/Rg/PageKr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_PageKr.c" -o "$B/o/Rg_PageKr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Charset.olean" -c "$B/c/Rg_Charset.c" "src/Rg/Charset.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Charset.c" -o "$B/o/Rg_Charset.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/InputCodec.olean" -c "$B/c/Rg_InputCodec.c" "src/Rg/InputCodec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_InputCodec.c" -o "$B/o/Rg_InputCodec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Input.olean" -c "$B/c/Rg_Input.c" "src/Rg/Input.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Input.c" -o "$B/o/Rg_Input.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexCode.olean" -c "$B/c/Rg_RegexCode.c" "src/Rg/RegexCode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexCode.c" -o "$B/o/Rg_RegexCode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Runtime.olean" -c "$B/c/Rg_Runtime.c" "src/Rg/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Runtime.c" -o "$B/o/Rg_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Render.olean" -c "$B/c/Rg_Render.c" "src/Rg/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Render.c" -o "$B/o/Rg_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexLiteral.olean" -c "$B/c/Rg_RegexLiteral.c" "src/Rg/RegexLiteral.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexLiteral.c" -o "$B/o/Rg_RegexLiteral.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Cli.olean" -c "$B/c/Rg_Cli.c" "src/Rg/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Cli.c" -o "$B/o/Rg_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Json.olean" -c "$B/c/Rg_Json.c" "src/Rg/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Json.c" -o "$B/o/Rg_Json.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Man.olean" -c "$B/c/Rg_Man.c" "src/Rg/Man.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Man.c" -o "$B/o/Rg_Man.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Help.olean" -c "$B/c/Rg_Help.c" "src/Rg/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Help.c" -o "$B/o/Rg_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/RegexVM.olean" -c "$B/c/Rg_RegexVM.c" "src/Rg/RegexVM.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_RegexVM.c" -o "$B/o/Rg_RegexVM.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Pipe.olean" -c "$B/c/Rg_Pipe.c" "src/Rg/Pipe.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Pipe.c" -o "$B/o/Rg_Pipe.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Completions.olean" -c "$B/c/Rg_Completions.c" "src/Rg/Completions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Completions.c" -o "$B/o/Rg_Completions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Control.olean" -c "$B/c/Rg_Control.c" "src/Rg/Control.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Control.c" -o "$B/o/Rg_Control.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Runner.olean" -c "$B/c/Rg_Runner.c" "src/Rg/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Runner.c" -o "$B/o/Rg_Runner.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Regex.olean" -c "$B/c/Rg_Regex.c" "src/Rg/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Regex.c" -o "$B/o/Rg_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Walk.olean" -c "$B/c/Rg_Walk.c" "src/Rg/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Walk.c" -o "$B/o/Rg_Walk.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rg/Main.olean" -c "$B/c/Rg_Main.c" "src/Rg/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rg_Main.c" -o "$B/o/Rg_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Rg_Types.o" \
  "$B/o/Rg_Unicode.o" \
  "$B/o/Rg_RegexChar.o" \
  "$B/o/Rg_RegexAst.o" \
  "$B/o/Rg_RegexInput.o" \
  "$B/o/Rg_Width.o" \
  "$B/o/Rg_Links.o" \
  "$B/o/Rg_RenderLines.o" \
  "$B/o/Rg_RenderFmt.o" \
  "$B/o/Rg_InputRules.o" \
  "$B/o/Rg_InputProcess.o" \
  "$B/o/Rg_RegexLex.o" \
  "$B/o/Rg_RegexClass.o" \
  "$B/o/Rg_RegexParser.o" \
  "$B/o/Rg_PageBig.o" \
  "$B/o/Rg_WalkCatalog.o" \
  "$B/o/Rg_Log.o" \
  "$B/o/Rg_WalkGlob.o" \
  "$B/o/Rg_WalkFilters.o" \
  "$B/o/Rg_WalkIgnore.o" \
  "$B/o/Rg_Labels.o" \
  "$B/o/Rg_PageSj.o" \
  "$B/o/Rg_PageJp.o" \
  "$B/o/Rg_PageJpMore.o" \
  "$B/o/Rg_PageCn.o" \
  "$B/o/Rg_PageKr.o" \
  "$B/o/Rg_Charset.o" \
  "$B/o/Rg_InputCodec.o" \
  "$B/o/Rg_Input.o" \
  "$B/o/Rg_RegexCode.o" \
  "$B/o/Rg_Runtime.o" \
  "$B/o/Rg_Render.o" \
  "$B/o/Rg_RegexLiteral.o" \
  "$B/o/Rg_Cli.o" \
  "$B/o/Rg_Json.o" \
  "$B/o/Rg_Man.o" \
  "$B/o/Rg_Help.o" \
  "$B/o/Rg_RegexVM.o" \
  "$B/o/Rg_Pipe.o" \
  "$B/o/Rg_Completions.o" \
  "$B/o/Rg_Control.o" \
  "$B/o/Rg_Runner.o" \
  "$B/o/Rg_Regex.o" \
  "$B/o/Rg_Walk.o" \
  "$B/o/Rg_Main.o" \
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
