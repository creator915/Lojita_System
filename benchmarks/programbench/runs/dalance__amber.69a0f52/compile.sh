#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Amber"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Types.olean" -c "$B/c/Amber_Types.c" "src/Amber/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Types.c" -o "$B/o/Amber_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Pattern.olean" -c "$B/c/Amber_Pattern.c" "src/Amber/Pattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Pattern.c" -o "$B/o/Amber_Pattern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/ReUnicodeData.olean" -c "$B/c/Amber_ReUnicodeData.c" "src/Amber/ReUnicodeData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_ReUnicodeData.c" -o "$B/o/Amber_ReUnicodeData.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/ReUnicode.olean" -c "$B/c/Amber_ReUnicode.c" "src/Amber/ReUnicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_ReUnicode.c" -o "$B/o/Amber_ReUnicode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/ReSyntax.olean" -c "$B/c/Amber_ReSyntax.c" "src/Amber/ReSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_ReSyntax.c" -o "$B/o/Amber_ReSyntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Platform.olean" -c "$B/c/Amber_Platform.c" "src/Amber/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Platform.c" -o "$B/o/Amber_Platform.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Term.olean" -c "$B/c/Amber_Term.c" "src/Amber/Term.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Term.c" -o "$B/o/Amber_Term.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/ConfigToml.olean" -c "$B/c/Amber_ConfigToml.c" "src/Amber/ConfigToml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_ConfigToml.c" -o "$B/o/Amber_ConfigToml.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Cli.olean" -c "$B/c/Amber_Cli.c" "src/Amber/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Cli.c" -o "$B/o/Amber_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Edit.olean" -c "$B/c/Amber_Edit.c" "src/Amber/Edit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Edit.c" -o "$B/o/Amber_Edit.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Statistics.olean" -c "$B/c/Amber_Statistics.c" "src/Amber/Statistics.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Statistics.c" -o "$B/o/Amber_Statistics.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Engine.olean" -c "$B/c/Amber_Engine.c" "src/Amber/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Engine.c" -o "$B/o/Amber_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Literal.olean" -c "$B/c/Amber_Literal.c" "src/Amber/Literal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Literal.c" -o "$B/o/Amber_Literal.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Preview.olean" -c "$B/c/Amber_Preview.c" "src/Amber/Preview.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Preview.c" -o "$B/o/Amber_Preview.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/ReClass.olean" -c "$B/c/Amber_ReClass.c" "src/Amber/ReClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_ReClass.c" -o "$B/o/Amber_ReClass.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/ParseRe.olean" -c "$B/c/Amber_ParseRe.c" "src/Amber/ParseRe.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_ParseRe.c" -o "$B/o/Amber_ParseRe.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Inputs.olean" -c "$B/c/Amber_Inputs.c" "src/Amber/Inputs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Inputs.c" -o "$B/o/Amber_Inputs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Walk.olean" -c "$B/c/Amber_Walk.c" "src/Amber/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Walk.c" -o "$B/o/Amber_Walk.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Amber/Main.olean" -c "$B/c/Amber_Main.c" "src/Amber/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Amber_Main.c" -o "$B/o/Amber_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Amber_Types.o" \
  "$B/o/Amber_Pattern.o" \
  "$B/o/Amber_ReUnicodeData.o" \
  "$B/o/Amber_ReUnicode.o" \
  "$B/o/Amber_ReSyntax.o" \
  "$B/o/Amber_Platform.o" \
  "$B/o/Amber_Term.o" \
  "$B/o/Amber_ConfigToml.o" \
  "$B/o/Amber_Cli.o" \
  "$B/o/Amber_Edit.o" \
  "$B/o/Amber_Statistics.o" \
  "$B/o/Amber_Engine.o" \
  "$B/o/Amber_Literal.o" \
  "$B/o/Amber_Preview.o" \
  "$B/o/Amber_ReClass.o" \
  "$B/o/Amber_ParseRe.o" \
  "$B/o/Amber_Inputs.o" \
  "$B/o/Amber_Walk.o" \
  "$B/o/Amber_Main.o" \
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
