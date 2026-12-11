#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Tokei"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Types.olean" -c "$B/c/Tokei_Types.c" "src/Tokei/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Types.c" -o "$B/o/Tokei_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Platform.olean" -c "$B/c/Tokei_Platform.c" "src/Tokei/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Platform.c" -o "$B/o/Tokei_Platform.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Diagnostics.olean" -c "$B/c/Tokei_Diagnostics.c" "src/Tokei/Diagnostics.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Diagnostics.c" -o "$B/o/Tokei_Diagnostics.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Catalog.olean" -c "$B/c/Tokei_Catalog.c" "src/Tokei/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Catalog.c" -o "$B/o/Tokei_Catalog.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Logging.olean" -c "$B/c/Tokei_Logging.c" "src/Tokei/Logging.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Logging.c" -o "$B/o/Tokei_Logging.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Issues.olean" -c "$B/c/Tokei_Issues.c" "src/Tokei/Issues.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Issues.c" -o "$B/o/Tokei_Issues.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Config.olean" -c "$B/c/Tokei_Config.c" "src/Tokei/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Config.c" -o "$B/o/Tokei_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Scan.olean" -c "$B/c/Tokei_Scan.c" "src/Tokei/Scan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Scan.c" -o "$B/o/Tokei_Scan.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Terminal.olean" -c "$B/c/Tokei_Terminal.c" "src/Tokei/Terminal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Terminal.c" -o "$B/o/Tokei_Terminal.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Driver.olean" -c "$B/c/Tokei_Driver.c" "src/Tokei/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Driver.c" -o "$B/o/Tokei_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Embed.olean" -c "$B/c/Tokei_Embed.c" "src/Tokei/Embed.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Embed.c" -o "$B/o/Tokei_Embed.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Ignore.olean" -c "$B/c/Tokei_Ignore.c" "src/Tokei/Ignore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Ignore.c" -o "$B/o/Tokei_Ignore.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Lex.olean" -c "$B/c/Tokei_Lex.c" "src/Tokei/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Lex.c" -o "$B/o/Tokei_Lex.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/JsonSyntax.olean" -c "$B/c/Tokei_JsonSyntax.c" "src/Tokei/JsonSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_JsonSyntax.c" -o "$B/o/Tokei_JsonSyntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Cli.olean" -c "$B/c/Tokei_Cli.c" "src/Tokei/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Cli.c" -o "$B/o/Tokei_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/JsonInput.olean" -c "$B/c/Tokei_JsonInput.c" "src/Tokei/JsonInput.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_JsonInput.c" -o "$B/o/Tokei_JsonInput.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Json.olean" -c "$B/c/Tokei_Json.c" "src/Tokei/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Json.c" -o "$B/o/Tokei_Json.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Table.olean" -c "$B/c/Tokei_Table.c" "src/Tokei/Table.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Table.c" -o "$B/o/Tokei_Table.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Detect.olean" -c "$B/c/Tokei_Detect.c" "src/Tokei/Detect.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Detect.c" -o "$B/o/Tokei_Detect.o"
"$TC/bin/lean" -R src -o "$B/lean/Tokei/Main.olean" -c "$B/c/Tokei_Main.c" "src/Tokei/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tokei_Main.c" -o "$B/o/Tokei_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Tokei_Types.o" \
  "$B/o/Tokei_Platform.o" \
  "$B/o/Tokei_Diagnostics.o" \
  "$B/o/Tokei_Catalog.o" \
  "$B/o/Tokei_Logging.o" \
  "$B/o/Tokei_Issues.o" \
  "$B/o/Tokei_Config.o" \
  "$B/o/Tokei_Scan.o" \
  "$B/o/Tokei_Terminal.o" \
  "$B/o/Tokei_Driver.o" \
  "$B/o/Tokei_Embed.o" \
  "$B/o/Tokei_Ignore.o" \
  "$B/o/Tokei_Lex.o" \
  "$B/o/Tokei_JsonSyntax.o" \
  "$B/o/Tokei_Cli.o" \
  "$B/o/Tokei_JsonInput.o" \
  "$B/o/Tokei_Json.o" \
  "$B/o/Tokei_Table.o" \
  "$B/o/Tokei_Detect.o" \
  "$B/o/Tokei_Main.o" \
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
