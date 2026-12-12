#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Err"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Types.olean" -c "$B/c/Err_Types.c" "src/Err/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Types.c" -o "$B/o/Err_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Lex.olean" -c "$B/c/Err_Lex.c" "src/Err/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Lex.c" -o "$B/o/Err_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Eff.olean" -c "$B/c/Err_Eff.c" "src/Err/Eff.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Eff.c" -o "$B/o/Err_Eff.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Load.olean" -c "$B/c/Err_Load.c" "src/Err/Load.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Load.c" -o "$B/o/Err_Load.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Cli.olean" -c "$B/c/Err_Cli.c" "src/Err/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Cli.c" -o "$B/o/Err_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Go.olean" -c "$B/c/Err_Go.c" "src/Err/Go.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Go.c" -o "$B/o/Err_Go.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Diag.olean" -c "$B/c/Err_Diag.c" "src/Err/Diag.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Diag.c" -o "$B/o/Err_Diag.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Expr.olean" -c "$B/c/Err_Expr.c" "src/Err/Expr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Expr.c" -o "$B/o/Err_Expr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Check.olean" -c "$B/c/Err_Check.c" "src/Err/Check.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Check.c" -o "$B/o/Err_Check.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Err/Main.olean" -c "$B/c/Err_Main.c" "src/Err/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Err_Main.c" -o "$B/o/Err_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Err_Types.o" \
  "$B/o/Err_Lex.o" \
  "$B/o/Err_Eff.o" \
  "$B/o/Err_Load.o" \
  "$B/o/Err_Cli.o" \
  "$B/o/Err_Go.o" \
  "$B/o/Err_Diag.o" \
  "$B/o/Err_Expr.o" \
  "$B/o/Err_Check.o" \
  "$B/o/Err_Main.o" \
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
