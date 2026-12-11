#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Melody"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Types.olean" -c "$B/c/Melody_Types.c" "src/Melody/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Types.c" -o "$B/o/Melody_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Console.olean" -c "$B/c/Melody_Console.c" "src/Melody/Console.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Console.c" -o "$B/o/Melody_Console.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Cli.olean" -c "$B/c/Melody_Cli.c" "src/Melody/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Cli.c" -o "$B/o/Melody_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Completions.olean" -c "$B/c/Melody_Completions.c" "src/Melody/Completions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Completions.c" -o "$B/o/Melody_Completions.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Action.olean" -c "$B/c/Melody_Action.c" "src/Melody/Action.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Action.c" -o "$B/o/Melody_Action.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Repl.olean" -c "$B/c/Melody_Repl.c" "src/Melody/Repl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Repl.c" -o "$B/o/Melody_Repl.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Driver.olean" -c "$B/c/Melody_Driver.c" "src/Melody/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Driver.c" -o "$B/o/Melody_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Unicode.olean" -c "$B/c/Melody_Unicode.c" "src/Melody/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Unicode.c" -o "$B/o/Melody_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Matcher.olean" -c "$B/c/Melody_Matcher.c" "src/Melody/Matcher.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Matcher.c" -o "$B/o/Melody_Matcher.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Syntax.olean" -c "$B/c/Melody_Syntax.c" "src/Melody/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Syntax.c" -o "$B/o/Melody_Syntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Compiler.olean" -c "$B/c/Melody_Compiler.c" "src/Melody/Compiler.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Compiler.c" -o "$B/o/Melody_Compiler.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Quant.olean" -c "$B/c/Melody_Quant.c" "src/Melody/Quant.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Quant.c" -o "$B/o/Melody_Quant.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Atoms.olean" -c "$B/c/Melody_Atoms.c" "src/Melody/Atoms.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Atoms.c" -o "$B/o/Melody_Atoms.o"
"$TC/bin/lean" -R src -o "$B/lean/Melody/Main.olean" -c "$B/c/Melody_Main.c" "src/Melody/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Melody_Main.c" -o "$B/o/Melody_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Melody_Types.o" \
  "$B/o/Melody_Console.o" \
  "$B/o/Melody_Cli.o" \
  "$B/o/Melody_Completions.o" \
  "$B/o/Melody_Action.o" \
  "$B/o/Melody_Repl.o" \
  "$B/o/Melody_Driver.o" \
  "$B/o/Melody_Unicode.o" \
  "$B/o/Melody_Matcher.o" \
  "$B/o/Melody_Syntax.o" \
  "$B/o/Melody_Compiler.o" \
  "$B/o/Melody_Quant.o" \
  "$B/o/Melody_Atoms.o" \
  "$B/o/Melody_Main.o" \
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
