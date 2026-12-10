#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Spin"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Types.olean" -c "$B/c/Spin_Types.c" "src/Spin/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Types.c" -o "$B/o/Spin_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Host.olean" -c "$B/c/Spin_Host.c" "src/Spin/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Host.c" -o "$B/o/Spin_Host.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Stream.olean" -c "$B/c/Spin_Stream.c" "src/Spin/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Stream.c" -o "$B/o/Spin_Stream.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Driver.olean" -c "$B/c/Spin_Driver.c" "src/Spin/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Driver.c" -o "$B/o/Spin_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Words.olean" -c "$B/c/Spin_Words.c" "src/Spin/Words.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Words.c" -o "$B/o/Spin_Words.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Ansi.olean" -c "$B/c/Spin_Ansi.c" "src/Spin/Ansi.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Ansi.c" -o "$B/o/Spin_Ansi.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Lex.olean" -c "$B/c/Spin_Lex.c" "src/Spin/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Lex.c" -o "$B/o/Spin_Lex.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Runes.olean" -c "$B/c/Spin_Runes.c" "src/Spin/Runes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Runes.c" -o "$B/o/Spin_Runes.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/TomlBase.olean" -c "$B/c/Spin_TomlBase.c" "src/Spin/TomlBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_TomlBase.c" -o "$B/o/Spin_TomlBase.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/TomlLex.olean" -c "$B/c/Spin_TomlLex.c" "src/Spin/TomlLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_TomlLex.c" -o "$B/o/Spin_TomlLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Toml.olean" -c "$B/c/Spin_Toml.c" "src/Spin/Toml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Toml.c" -o "$B/o/Spin_Toml.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/RxBase.olean" -c "$B/c/Spin_RxBase.c" "src/Spin/RxBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_RxBase.c" -o "$B/o/Spin_RxBase.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/RxParse.olean" -c "$B/c/Spin_RxParse.c" "src/Spin/RxParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_RxParse.c" -o "$B/o/Spin_RxParse.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Cli.olean" -c "$B/c/Spin_Cli.c" "src/Spin/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Cli.c" -o "$B/o/Spin_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Json.olean" -c "$B/c/Spin_Json.c" "src/Spin/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Json.c" -o "$B/o/Spin_Json.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Net.olean" -c "$B/c/Spin_Net.c" "src/Spin/Net.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Net.c" -o "$B/o/Spin_Net.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/ThemeRegex.olean" -c "$B/c/Spin_ThemeRegex.c" "src/Spin/ThemeRegex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_ThemeRegex.c" -o "$B/o/Spin_ThemeRegex.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Highlight.olean" -c "$B/c/Spin_Highlight.c" "src/Spin/Highlight.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Highlight.c" -o "$B/o/Spin_Highlight.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/ThemeSchema.olean" -c "$B/c/Spin_ThemeSchema.c" "src/Spin/ThemeSchema.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_ThemeSchema.c" -o "$B/o/Spin_ThemeSchema.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Theme.olean" -c "$B/c/Spin_Theme.c" "src/Spin/Theme.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Theme.c" -o "$B/o/Spin_Theme.o"
"$TC/bin/lean" -R src -o "$B/lean/Spin/Main.olean" -c "$B/c/Spin_Main.c" "src/Spin/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Spin_Main.c" -o "$B/o/Spin_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Spin_Types.o" \
  "$B/o/Spin_Host.o" \
  "$B/o/Spin_Stream.o" \
  "$B/o/Spin_Driver.o" \
  "$B/o/Spin_Words.o" \
  "$B/o/Spin_Ansi.o" \
  "$B/o/Spin_Lex.o" \
  "$B/o/Spin_Runes.o" \
  "$B/o/Spin_TomlBase.o" \
  "$B/o/Spin_TomlLex.o" \
  "$B/o/Spin_Toml.o" \
  "$B/o/Spin_RxBase.o" \
  "$B/o/Spin_RxParse.o" \
  "$B/o/Spin_Cli.o" \
  "$B/o/Spin_Json.o" \
  "$B/o/Spin_Net.o" \
  "$B/o/Spin_ThemeRegex.o" \
  "$B/o/Spin_Highlight.o" \
  "$B/o/Spin_ThemeSchema.o" \
  "$B/o/Spin_Theme.o" \
  "$B/o/Spin_Main.o" \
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
