#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Grex"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Types.olean" -c "$B/c/Grex_Types.c" "src/Grex/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Types.c" -o "$B/o/Grex_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Automaton.olean" -c "$B/c/Grex_Automaton.c" "src/Grex/Automaton.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Automaton.c" -o "$B/o/Grex_Automaton.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/TokenUnicode.olean" -c "$B/c/Grex_TokenUnicode.c" "src/Grex/TokenUnicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_TokenUnicode.c" -o "$B/o/Grex_TokenUnicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Tokens.olean" -c "$B/c/Grex_Tokens.c" "src/Grex/Tokens.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Tokens.c" -o "$B/o/Grex_Tokens.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/HelpEnv.olean" -c "$B/c/Grex_HelpEnv.c" "src/Grex/HelpEnv.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_HelpEnv.c" -o "$B/o/Grex_HelpEnv.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Stream.olean" -c "$B/c/Grex_Stream.c" "src/Grex/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Stream.c" -o "$B/o/Grex_Stream.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Repeat.olean" -c "$B/c/Grex_Repeat.c" "src/Grex/Repeat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Repeat.c" -o "$B/o/Grex_Repeat.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Ranges.olean" -c "$B/c/Grex_Ranges.c" "src/Grex/Ranges.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Ranges.c" -o "$B/o/Grex_Ranges.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Algebra.olean" -c "$B/c/Grex_Algebra.c" "src/Grex/Algebra.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Algebra.c" -o "$B/o/Grex_Algebra.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Render.olean" -c "$B/c/Grex_Render.c" "src/Grex/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Render.c" -o "$B/o/Grex_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Match.olean" -c "$B/c/Grex_Match.c" "src/Grex/Match.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Match.c" -o "$B/o/Grex_Match.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Diagnostics.olean" -c "$B/c/Grex_Diagnostics.c" "src/Grex/Diagnostics.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Diagnostics.c" -o "$B/o/Grex_Diagnostics.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Generate.olean" -c "$B/c/Grex_Generate.c" "src/Grex/Generate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Generate.c" -o "$B/o/Grex_Generate.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Cli.olean" -c "$B/c/Grex_Cli.c" "src/Grex/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Cli.c" -o "$B/o/Grex_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Grex/Main.olean" -c "$B/c/Grex_Main.c" "src/Grex/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Grex_Main.c" -o "$B/o/Grex_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Grex_Types.o" \
  "$B/o/Grex_Automaton.o" \
  "$B/o/Grex_TokenUnicode.o" \
  "$B/o/Grex_Tokens.o" \
  "$B/o/Grex_HelpEnv.o" \
  "$B/o/Grex_Stream.o" \
  "$B/o/Grex_Repeat.o" \
  "$B/o/Grex_Ranges.o" \
  "$B/o/Grex_Algebra.o" \
  "$B/o/Grex_Render.o" \
  "$B/o/Grex_Match.o" \
  "$B/o/Grex_Diagnostics.o" \
  "$B/o/Grex_Generate.o" \
  "$B/o/Grex_Cli.o" \
  "$B/o/Grex_Main.o" \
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
