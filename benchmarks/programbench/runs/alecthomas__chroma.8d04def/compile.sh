#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Chrom"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Types.olean" -c "$B/c/Chrom_Types.c" "src/Chrom/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Types.c" -o "$B/o/Chrom_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Registry.olean" -c "$B/c/Chrom_Registry.c" "src/Chrom/Registry.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Registry.c" -o "$B/o/Chrom_Registry.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Themes.olean" -c "$B/c/Chrom_Themes.c" "src/Chrom/Themes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Themes.c" -o "$B/o/Chrom_Themes.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Profiles.olean" -c "$B/c/Chrom_Profiles.c" "src/Chrom/Profiles.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Profiles.c" -o "$B/o/Chrom_Profiles.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Export.olean" -c "$B/c/Chrom_Export.c" "src/Chrom/Export.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Export.c" -o "$B/o/Chrom_Export.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Profile.olean" -c "$B/c/Chrom_Profile.c" "src/Chrom/Profile.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Profile.c" -o "$B/o/Chrom_Profile.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Driver.olean" -c "$B/c/Chrom_Driver.c" "src/Chrom/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Driver.c" -o "$B/o/Chrom_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgScan.olean" -c "$B/c/Chrom_ProgScan.c" "src/Chrom/ProgScan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgScan.c" -o "$B/o/Chrom_ProgScan.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgWords.olean" -c "$B/c/Chrom_ProgWords.c" "src/Chrom/ProgWords.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgWords.c" -o "$B/o/Chrom_ProgWords.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgRust.olean" -c "$B/c/Chrom_ProgRust.c" "src/Chrom/ProgRust.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgRust.c" -o "$B/o/Chrom_ProgRust.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Data.olean" -c "$B/c/Chrom_Data.c" "src/Chrom/Data.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Data.c" -o "$B/o/Chrom_Data.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Markup.olean" -c "$B/c/Chrom_Markup.c" "src/Chrom/Markup.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Markup.c" -o "$B/o/Chrom_Markup.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgFamilyBase.olean" -c "$B/c/Chrom_ProgFamilyBase.c" "src/Chrom/ProgFamilyBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgFamilyBase.c" -o "$B/o/Chrom_ProgFamilyBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Html.olean" -c "$B/c/Chrom_Html.c" "src/Chrom/Html.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Html.c" -o "$B/o/Chrom_Html.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Regex.olean" -c "$B/c/Chrom_Regex.c" "src/Chrom/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Regex.c" -o "$B/o/Chrom_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Style.olean" -c "$B/c/Chrom_Style.c" "src/Chrom/Style.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Style.c" -o "$B/o/Chrom_Style.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/UserLexer.olean" -c "$B/c/Chrom_UserLexer.c" "src/Chrom/UserLexer.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_UserLexer.c" -o "$B/o/Chrom_UserLexer.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgGo.olean" -c "$B/c/Chrom_ProgGo.c" "src/Chrom/ProgGo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgGo.c" -o "$B/o/Chrom_ProgGo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgPython.olean" -c "$B/c/Chrom_ProgPython.c" "src/Chrom/ProgPython.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgPython.c" -o "$B/o/Chrom_ProgPython.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgJS.olean" -c "$B/c/Chrom_ProgJS.c" "src/Chrom/ProgJS.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgJS.c" -o "$B/o/Chrom_ProgJS.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgC.olean" -c "$B/c/Chrom_ProgC.c" "src/Chrom/ProgC.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgC.c" -o "$B/o/Chrom_ProgC.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgJava.olean" -c "$B/c/Chrom_ProgJava.c" "src/Chrom/ProgJava.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgJava.c" -o "$B/o/Chrom_ProgJava.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/ProgFamily.olean" -c "$B/c/Chrom_ProgFamily.c" "src/Chrom/ProgFamily.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_ProgFamily.c" -o "$B/o/Chrom_ProgFamily.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Prog.olean" -c "$B/c/Chrom_Prog.c" "src/Chrom/Prog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Prog.c" -o "$B/o/Chrom_Prog.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Args.olean" -c "$B/c/Chrom_Args.c" "src/Chrom/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Args.c" -o "$B/o/Chrom_Args.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Render.olean" -c "$B/c/Chrom_Render.c" "src/Chrom/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Render.c" -o "$B/o/Chrom_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Scripts.olean" -c "$B/c/Chrom_Scripts.c" "src/Chrom/Scripts.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Scripts.c" -o "$B/o/Chrom_Scripts.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Template.olean" -c "$B/c/Chrom_Template.c" "src/Chrom/Template.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Template.c" -o "$B/o/Chrom_Template.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Trace.olean" -c "$B/c/Chrom_Trace.c" "src/Chrom/Trace.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Trace.c" -o "$B/o/Chrom_Trace.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Family.olean" -c "$B/c/Chrom_Family.c" "src/Chrom/Family.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Family.c" -o "$B/o/Chrom_Family.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/TokenLaws.olean" -c "$B/c/Chrom_TokenLaws.c" "src/Chrom/TokenLaws.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_TokenLaws.c" -o "$B/o/Chrom_TokenLaws.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Chrom/Main.olean" -c "$B/c/Chrom_Main.c" "src/Chrom/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Chrom_Main.c" -o "$B/o/Chrom_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Chrom_Types.o" \
  "$B/o/Chrom_Registry.o" \
  "$B/o/Chrom_Themes.o" \
  "$B/o/Chrom_Profiles.o" \
  "$B/o/Chrom_Export.o" \
  "$B/o/Chrom_Profile.o" \
  "$B/o/Chrom_Driver.o" \
  "$B/o/Chrom_ProgScan.o" \
  "$B/o/Chrom_ProgWords.o" \
  "$B/o/Chrom_ProgRust.o" \
  "$B/o/Chrom_Data.o" \
  "$B/o/Chrom_Markup.o" \
  "$B/o/Chrom_ProgFamilyBase.o" \
  "$B/o/Chrom_Html.o" \
  "$B/o/Chrom_Regex.o" \
  "$B/o/Chrom_Style.o" \
  "$B/o/Chrom_UserLexer.o" \
  "$B/o/Chrom_ProgGo.o" \
  "$B/o/Chrom_ProgPython.o" \
  "$B/o/Chrom_ProgJS.o" \
  "$B/o/Chrom_ProgC.o" \
  "$B/o/Chrom_ProgJava.o" \
  "$B/o/Chrom_ProgFamily.o" \
  "$B/o/Chrom_Prog.o" \
  "$B/o/Chrom_Args.o" \
  "$B/o/Chrom_Render.o" \
  "$B/o/Chrom_Scripts.o" \
  "$B/o/Chrom_Template.o" \
  "$B/o/Chrom_Trace.o" \
  "$B/o/Chrom_Family.o" \
  "$B/o/Chrom_TokenLaws.o" \
  "$B/o/Chrom_Main.o" \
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
