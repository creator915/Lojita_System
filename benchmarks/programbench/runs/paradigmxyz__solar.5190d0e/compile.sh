#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Solar"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Types.olean" -c "$B/c/Solar_Types.c" "src/Solar/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Types.c" -o "$B/o/Solar_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Ast.olean" -c "$B/c/Solar_Ast.c" "src/Solar/Ast.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Ast.c" -o "$B/o/Solar_Ast.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Lex.olean" -c "$B/c/Solar_Lex.c" "src/Solar/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Lex.c" -o "$B/o/Solar_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Parser.olean" -c "$B/c/Solar_Parser.c" "src/Solar/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Parser.c" -o "$B/o/Solar_Parser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Keccak.olean" -c "$B/c/Solar_Keccak.c" "src/Solar/Keccak.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Keccak.c" -o "$B/o/Solar_Keccak.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Abi.olean" -c "$B/c/Solar_Abi.c" "src/Solar/Abi.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Abi.c" -o "$B/o/Solar_Abi.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Validate.olean" -c "$B/c/Solar_Validate.c" "src/Solar/Validate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Validate.c" -o "$B/o/Solar_Validate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Sema.olean" -c "$B/c/Solar_Sema.c" "src/Solar/Sema.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Sema.c" -o "$B/o/Solar_Sema.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Render.olean" -c "$B/c/Solar_Render.c" "src/Solar/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Render.c" -o "$B/o/Solar_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Load.olean" -c "$B/c/Solar_Load.c" "src/Solar/Load.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Load.c" -o "$B/o/Solar_Load.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Debug.olean" -c "$B/c/Solar_Debug.c" "src/Solar/Debug.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Debug.c" -o "$B/o/Solar_Debug.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Cli.olean" -c "$B/c/Solar_Cli.c" "src/Solar/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Cli.c" -o "$B/o/Solar_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Solar/Main.olean" -c "$B/c/Solar_Main.c" "src/Solar/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Solar_Main.c" -o "$B/o/Solar_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Solar_Types.o" \
  "$B/o/Solar_Ast.o" \
  "$B/o/Solar_Lex.o" \
  "$B/o/Solar_Parser.o" \
  "$B/o/Solar_Keccak.o" \
  "$B/o/Solar_Abi.o" \
  "$B/o/Solar_Validate.o" \
  "$B/o/Solar_Sema.o" \
  "$B/o/Solar_Render.o" \
  "$B/o/Solar_Load.o" \
  "$B/o/Solar_Debug.o" \
  "$B/o/Solar_Cli.o" \
  "$B/o/Solar_Main.o" \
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
