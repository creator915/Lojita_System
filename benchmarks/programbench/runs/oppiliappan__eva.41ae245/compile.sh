#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Eva"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Types.olean" -c "$B/c/Eva_Types.c" "src/Eva/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Types.c" -o "$B/o/Eva_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Parser.olean" -c "$B/c/Eva_Parser.c" "src/Eva/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Parser.c" -o "$B/o/Eva_Parser.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Math.olean" -c "$B/c/Eva_Math.c" "src/Eva/Math.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Math.c" -o "$B/o/Eva_Math.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Number.olean" -c "$B/c/Eva_Number.c" "src/Eva/Number.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Number.c" -o "$B/o/Eva_Number.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Eval.olean" -c "$B/c/Eva_Eval.c" "src/Eva/Eval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Eval.c" -o "$B/o/Eva_Eval.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Cli.olean" -c "$B/c/Eva_Cli.c" "src/Eva/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Cli.c" -o "$B/o/Eva_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Console.olean" -c "$B/c/Eva_Console.c" "src/Eva/Console.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Console.c" -o "$B/o/Eva_Console.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Shell.olean" -c "$B/c/Eva_Shell.c" "src/Eva/Shell.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Shell.c" -o "$B/o/Eva_Shell.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Terminal.olean" -c "$B/c/Eva_Terminal.c" "src/Eva/Terminal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Terminal.c" -o "$B/o/Eva_Terminal.o"
"$TC/bin/lean" -R src -o "$B/lean/Eva/Main.olean" -c "$B/c/Eva_Main.c" "src/Eva/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eva_Main.c" -o "$B/o/Eva_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Eva_Types.o" \
  "$B/o/Eva_Parser.o" \
  "$B/o/Eva_Math.o" \
  "$B/o/Eva_Number.o" \
  "$B/o/Eva_Eval.o" \
  "$B/o/Eva_Cli.o" \
  "$B/o/Eva_Console.o" \
  "$B/o/Eva_Shell.o" \
  "$B/o/Eva_Terminal.o" \
  "$B/o/Eva_Main.o" \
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
