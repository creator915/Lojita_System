#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Srgn"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Types.olean" -c "$B/c/Srgn_Types.c" "src/Srgn/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Types.c" -o "$B/o/Srgn_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/ActionData.olean" -c "$B/c/Srgn_ActionData.c" "src/Srgn/ActionData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_ActionData.c" -o "$B/o/Srgn_ActionData.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangLex.olean" -c "$B/c/Srgn_LangLex.c" "src/Srgn/LangLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangLex.c" -o "$B/o/Srgn_LangLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangModel.olean" -c "$B/c/Srgn_LangModel.c" "src/Srgn/LangModel.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangModel.c" -o "$B/o/Srgn_LangModel.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/CRefine.olean" -c "$B/c/Srgn_CRefine.c" "src/Srgn/CRefine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_CRefine.c" -o "$B/o/Srgn_CRefine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Engine.olean" -c "$B/c/Srgn_Engine.c" "src/Srgn/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Engine.c" -o "$B/o/Srgn_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Platform.olean" -c "$B/c/Srgn_Platform.c" "src/Srgn/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Platform.c" -o "$B/o/Srgn_Platform.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Driver.olean" -c "$B/c/Srgn_Driver.c" "src/Srgn/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Driver.c" -o "$B/o/Srgn_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangGo.olean" -c "$B/c/Srgn_LangGo.c" "src/Srgn/LangGo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangGo.c" -o "$B/o/Srgn_LangGo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangTs.olean" -c "$B/c/Srgn_LangTs.c" "src/Srgn/LangTs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangTs.c" -o "$B/o/Srgn_LangTs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/RuneData.olean" -c "$B/c/Srgn_RuneData.c" "src/Srgn/RuneData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_RuneData.c" -o "$B/o/Srgn_RuneData.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Interpolation.olean" -c "$B/c/Srgn_Interpolation.c" "src/Srgn/Interpolation.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Interpolation.c" -o "$B/o/Srgn_Interpolation.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Regex.olean" -c "$B/c/Srgn_Regex.c" "src/Srgn/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Regex.c" -o "$B/o/Srgn_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangPattern.olean" -c "$B/c/Srgn_LangPattern.c" "src/Srgn/LangPattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangPattern.c" -o "$B/o/Srgn_LangPattern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangQuery.olean" -c "$B/c/Srgn_LangQuery.c" "src/Srgn/LangQuery.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangQuery.c" -o "$B/o/Srgn_LangQuery.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Titlecase.olean" -c "$B/c/Srgn_Titlecase.c" "src/Srgn/Titlecase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Titlecase.c" -o "$B/o/Srgn_Titlecase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Actions.olean" -c "$B/c/Srgn_Actions.c" "src/Srgn/Actions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Actions.c" -o "$B/o/Srgn_Actions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/FileLanguage.olean" -c "$B/c/Srgn_FileLanguage.c" "src/Srgn/FileLanguage.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_FileLanguage.c" -o "$B/o/Srgn_FileLanguage.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/FilePattern.olean" -c "$B/c/Srgn_FilePattern.c" "src/Srgn/FilePattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_FilePattern.c" -o "$B/o/Srgn_FilePattern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Render.olean" -c "$B/c/Srgn_Render.c" "src/Srgn/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Render.c" -o "$B/o/Srgn_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangCs.olean" -c "$B/c/Srgn_LangCs.c" "src/Srgn/LangCs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangCs.c" -o "$B/o/Srgn_LangCs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/GtRefine.olean" -c "$B/c/Srgn_GtRefine.c" "src/Srgn/GtRefine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_GtRefine.c" -o "$B/o/Srgn_GtRefine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangHcl.olean" -c "$B/c/Srgn_LangHcl.c" "src/Srgn/LangHcl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangHcl.c" -o "$B/o/Srgn_LangHcl.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangPy.olean" -c "$B/c/Srgn_LangPy.c" "src/Srgn/LangPy.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangPy.c" -o "$B/o/Srgn_LangPy.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangRust.olean" -c "$B/c/Srgn_LangRust.c" "src/Srgn/LangRust.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangRust.c" -o "$B/o/Srgn_LangRust.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/LangC.olean" -c "$B/c/Srgn_LangC.c" "src/Srgn/LangC.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_LangC.c" -o "$B/o/Srgn_LangC.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Language.olean" -c "$B/c/Srgn_Language.c" "src/Srgn/Language.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Language.c" -o "$B/o/Srgn_Language.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/FileIgnore.olean" -c "$B/c/Srgn_FileIgnore.c" "src/Srgn/FileIgnore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_FileIgnore.c" -o "$B/o/Srgn_FileIgnore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/FileReads.olean" -c "$B/c/Srgn_FileReads.c" "src/Srgn/FileReads.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_FileReads.c" -o "$B/o/Srgn_FileReads.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Files.olean" -c "$B/c/Srgn_Files.c" "src/Srgn/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Files.c" -o "$B/o/Srgn_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Help.olean" -c "$B/c/Srgn_Help.c" "src/Srgn/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Help.c" -o "$B/o/Srgn_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Cli.olean" -c "$B/c/Srgn_Cli.c" "src/Srgn/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Cli.c" -o "$B/o/Srgn_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Srgn/Main.olean" -c "$B/c/Srgn_Main.c" "src/Srgn/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Srgn_Main.c" -o "$B/o/Srgn_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Srgn_Types.o" \
  "$B/o/Srgn_ActionData.o" \
  "$B/o/Srgn_LangLex.o" \
  "$B/o/Srgn_LangModel.o" \
  "$B/o/Srgn_CRefine.o" \
  "$B/o/Srgn_Engine.o" \
  "$B/o/Srgn_Platform.o" \
  "$B/o/Srgn_Driver.o" \
  "$B/o/Srgn_LangGo.o" \
  "$B/o/Srgn_LangTs.o" \
  "$B/o/Srgn_RuneData.o" \
  "$B/o/Srgn_Interpolation.o" \
  "$B/o/Srgn_Regex.o" \
  "$B/o/Srgn_LangPattern.o" \
  "$B/o/Srgn_LangQuery.o" \
  "$B/o/Srgn_Titlecase.o" \
  "$B/o/Srgn_Actions.o" \
  "$B/o/Srgn_FileLanguage.o" \
  "$B/o/Srgn_FilePattern.o" \
  "$B/o/Srgn_Render.o" \
  "$B/o/Srgn_LangCs.o" \
  "$B/o/Srgn_GtRefine.o" \
  "$B/o/Srgn_LangHcl.o" \
  "$B/o/Srgn_LangPy.o" \
  "$B/o/Srgn_LangRust.o" \
  "$B/o/Srgn_LangC.o" \
  "$B/o/Srgn_Language.o" \
  "$B/o/Srgn_FileIgnore.o" \
  "$B/o/Srgn_FileReads.o" \
  "$B/o/Srgn_Files.o" \
  "$B/o/Srgn_Help.o" \
  "$B/o/Srgn_Cli.o" \
  "$B/o/Srgn_Main.o" \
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
