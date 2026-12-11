#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Statix"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Types.olean" -c "$B/c/Statix_Types.c" "src/Statix/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Types.c" -o "$B/o/Statix_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/BindLint.olean" -c "$B/c/Statix_BindLint.c" "src/Statix/BindLint.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_BindLint.c" -o "$B/o/Statix_BindLint.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Lexer.olean" -c "$B/c/Statix_Lexer.c" "src/Statix/Lexer.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Lexer.c" -o "$B/o/Statix_Lexer.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Parser.olean" -c "$B/c/Statix_Parser.c" "src/Statix/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Parser.c" -o "$B/o/Statix_Parser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Render.olean" -c "$B/c/Statix_Render.c" "src/Statix/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Render.c" -o "$B/o/Statix_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Files.olean" -c "$B/c/Statix_Files.c" "src/Statix/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Files.c" -o "$B/o/Statix_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Cli.olean" -c "$B/c/Statix_Cli.c" "src/Statix/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Cli.c" -o "$B/o/Statix_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/ExprLint.olean" -c "$B/c/Statix_ExprLint.c" "src/Statix/ExprLint.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_ExprLint.c" -o "$B/o/Statix_ExprLint.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Engine.olean" -c "$B/c/Statix_Engine.c" "src/Statix/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Engine.c" -o "$B/o/Statix_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Runner.olean" -c "$B/c/Statix_Runner.c" "src/Statix/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Runner.c" -o "$B/o/Statix_Runner.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Config.olean" -c "$B/c/Statix_Config.c" "src/Statix/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Config.c" -o "$B/o/Statix_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Statix/Main.olean" -c "$B/c/Statix_Main.c" "src/Statix/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Statix_Main.c" -o "$B/o/Statix_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Statix_Types.o" \
  "$B/o/Statix_BindLint.o" \
  "$B/o/Statix_Lexer.o" \
  "$B/o/Statix_Parser.o" \
  "$B/o/Statix_Render.o" \
  "$B/o/Statix_Files.o" \
  "$B/o/Statix_Cli.o" \
  "$B/o/Statix_ExprLint.o" \
  "$B/o/Statix_Engine.o" \
  "$B/o/Statix_Runner.o" \
  "$B/o/Statix_Config.o" \
  "$B/o/Statix_Main.o" \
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
