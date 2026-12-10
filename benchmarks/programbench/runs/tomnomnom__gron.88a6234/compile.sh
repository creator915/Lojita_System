#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Gron"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Types.olean" -c "$B/c/Gron_Types.c" "src/Gron/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Types.c" -o "$B/o/Gron_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Ident.olean" -c "$B/c/Gron_Ident.c" "src/Gron/Ident.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Ident.c" -o "$B/o/Gron_Ident.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Args.olean" -c "$B/c/Gron_Args.c" "src/Gron/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Args.c" -o "$B/o/Gron_Args.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Process.olean" -c "$B/c/Gron_Process.c" "src/Gron/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Process.c" -o "$B/o/Gron_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Driver.olean" -c "$B/c/Gron_Driver.c" "src/Gron/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Driver.c" -o "$B/o/Gron_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Pretty.olean" -c "$B/c/Gron_Pretty.c" "src/Gron/Pretty.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Pretty.c" -o "$B/o/Gron_Pretty.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Forward.olean" -c "$B/c/Gron_Forward.c" "src/Gron/Forward.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Forward.c" -o "$B/o/Gron_Forward.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Parse.olean" -c "$B/c/Gron_Parse.c" "src/Gron/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Parse.c" -o "$B/o/Gron_Parse.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Fetch.olean" -c "$B/c/Gron_Fetch.c" "src/Gron/Fetch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Fetch.c" -o "$B/o/Gron_Fetch.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Decimal.olean" -c "$B/c/Gron_Decimal.c" "src/Gron/Decimal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Decimal.c" -o "$B/o/Gron_Decimal.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Reverse.olean" -c "$B/c/Gron_Reverse.c" "src/Gron/Reverse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Reverse.c" -o "$B/o/Gron_Reverse.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/JsonRows.olean" -c "$B/c/Gron_JsonRows.c" "src/Gron/JsonRows.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_JsonRows.c" -o "$B/o/Gron_JsonRows.o"
"$TC/bin/lean" -R src -o "$B/lean/Gron/Main.olean" -c "$B/c/Gron_Main.c" "src/Gron/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Gron_Main.c" -o "$B/o/Gron_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Gron_Types.o" \
  "$B/o/Gron_Ident.o" \
  "$B/o/Gron_Args.o" \
  "$B/o/Gron_Process.o" \
  "$B/o/Gron_Driver.o" \
  "$B/o/Gron_Pretty.o" \
  "$B/o/Gron_Forward.o" \
  "$B/o/Gron_Parse.o" \
  "$B/o/Gron_Fetch.o" \
  "$B/o/Gron_Decimal.o" \
  "$B/o/Gron_Reverse.o" \
  "$B/o/Gron_JsonRows.o" \
  "$B/o/Gron_Main.o" \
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
