#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Dead"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Types.olean" -c "$B/c/Dead_Types.c" "src/Dead/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Types.c" -o "$B/o/Dead_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Driver.olean" -c "$B/c/Dead_Driver.c" "src/Dead/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Driver.c" -o "$B/o/Dead_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Lex.olean" -c "$B/c/Dead_Lex.c" "src/Dead/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Lex.c" -o "$B/o/Dead_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/ParseBase.olean" -c "$B/c/Dead_ParseBase.c" "src/Dead/ParseBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_ParseBase.c" -o "$B/o/Dead_ParseBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/ParseForms.olean" -c "$B/c/Dead_ParseForms.c" "src/Dead/ParseForms.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_ParseForms.c" -o "$B/o/Dead_ParseForms.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Parse.olean" -c "$B/c/Dead_Parse.c" "src/Dead/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Parse.c" -o "$B/o/Dead_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Render.olean" -c "$B/c/Dead_Render.c" "src/Dead/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Render.c" -o "$B/o/Dead_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Analyze.olean" -c "$B/c/Dead_Analyze.c" "src/Dead/Analyze.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Analyze.c" -o "$B/o/Dead_Analyze.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Cli.olean" -c "$B/c/Dead_Cli.c" "src/Dead/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Cli.c" -o "$B/o/Dead_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Edit.olean" -c "$B/c/Dead_Edit.c" "src/Dead/Edit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Edit.c" -o "$B/o/Dead_Edit.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/CliStyle.olean" -c "$B/c/Dead_CliStyle.c" "src/Dead/CliStyle.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_CliStyle.c" -o "$B/o/Dead_CliStyle.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dead/Main.olean" -c "$B/c/Dead_Main.c" "src/Dead/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dead_Main.c" -o "$B/o/Dead_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Dead_Types.o" \
  "$B/o/Dead_Driver.o" \
  "$B/o/Dead_Lex.o" \
  "$B/o/Dead_ParseBase.o" \
  "$B/o/Dead_ParseForms.o" \
  "$B/o/Dead_Parse.o" \
  "$B/o/Dead_Render.o" \
  "$B/o/Dead_Analyze.o" \
  "$B/o/Dead_Cli.o" \
  "$B/o/Dead_Edit.o" \
  "$B/o/Dead_CliStyle.o" \
  "$B/o/Dead_Main.o" \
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
