#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Dupl"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Types.olean" -c "$B/c/Dupl_Types.c" "src/Dupl/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Types.c" -o "$B/o/Dupl_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Cli.olean" -c "$B/c/Dupl_Cli.c" "src/Dupl/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Cli.c" -o "$B/o/Dupl_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Posix.olean" -c "$B/c/Dupl_Posix.c" "src/Dupl/Posix.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Posix.c" -o "$B/o/Dupl_Posix.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Driver.olean" -c "$B/c/Dupl_Driver.c" "src/Dupl/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Driver.c" -o "$B/o/Dupl_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Lex.olean" -c "$B/c/Dupl_Lex.c" "src/Dupl/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Lex.c" -o "$B/o/Dupl_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Parse.olean" -c "$B/c/Dupl_Parse.c" "src/Dupl/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Parse.c" -o "$B/o/Dupl_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/ScanErrors.olean" -c "$B/c/Dupl_ScanErrors.c" "src/Dupl/ScanErrors.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_ScanErrors.c" -o "$B/o/Dupl_ScanErrors.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/TieSort.olean" -c "$B/c/Dupl_TieSort.c" "src/Dupl/TieSort.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_TieSort.c" -o "$B/o/Dupl_TieSort.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Render.olean" -c "$B/c/Dupl_Render.c" "src/Dupl/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Render.c" -o "$B/o/Dupl_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Expr.olean" -c "$B/c/Dupl_Expr.c" "src/Dupl/Expr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Expr.c" -o "$B/o/Dupl_Expr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Directives.olean" -c "$B/c/Dupl_Directives.c" "src/Dupl/Directives.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Directives.c" -o "$B/o/Dupl_Directives.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Analyze.olean" -c "$B/c/Dupl_Analyze.c" "src/Dupl/Analyze.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Analyze.c" -o "$B/o/Dupl_Analyze.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Order.olean" -c "$B/c/Dupl_Order.c" "src/Dupl/Order.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Order.c" -o "$B/o/Dupl_Order.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Match.olean" -c "$B/c/Dupl_Match.c" "src/Dupl/Match.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Match.c" -o "$B/o/Dupl_Match.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Dupl/Main.olean" -c "$B/c/Dupl_Main.c" "src/Dupl/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dupl_Main.c" -o "$B/o/Dupl_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Dupl_Types.o" \
  "$B/o/Dupl_Cli.o" \
  "$B/o/Dupl_Posix.o" \
  "$B/o/Dupl_Driver.o" \
  "$B/o/Dupl_Lex.o" \
  "$B/o/Dupl_Parse.o" \
  "$B/o/Dupl_ScanErrors.o" \
  "$B/o/Dupl_TieSort.o" \
  "$B/o/Dupl_Render.o" \
  "$B/o/Dupl_Expr.o" \
  "$B/o/Dupl_Directives.o" \
  "$B/o/Dupl_Analyze.o" \
  "$B/o/Dupl_Order.o" \
  "$B/o/Dupl_Match.o" \
  "$B/o/Dupl_Main.o" \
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
