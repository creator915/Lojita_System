#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Tparse"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Types.olean" -c "$B/c/Tparse_Types.c" "src/Tparse/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Types.c" -o "$B/o/Tparse_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/JsonLex.olean" -c "$B/c/Tparse_JsonLex.c" "src/Tparse/JsonLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_JsonLex.c" -o "$B/o/Tparse_JsonLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Parser.olean" -c "$B/c/Tparse_Parser.c" "src/Tparse/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Parser.c" -o "$B/o/Tparse_Parser.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Model.olean" -c "$B/c/Tparse_Model.c" "src/Tparse/Model.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Model.c" -o "$B/o/Tparse_Model.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Cells.olean" -c "$B/c/Tparse_Cells.c" "src/Tparse/Cells.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Cells.c" -o "$B/o/Tparse_Cells.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Tables.olean" -c "$B/c/Tparse_Tables.c" "src/Tparse/Tables.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Tables.c" -o "$B/o/Tparse_Tables.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Runtime.olean" -c "$B/c/Tparse_Runtime.c" "src/Tparse/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Runtime.c" -o "$B/o/Tparse_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Cli.olean" -c "$B/c/Tparse_Cli.c" "src/Tparse/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Cli.c" -o "$B/o/Tparse_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Diagnostic.olean" -c "$B/c/Tparse_Diagnostic.c" "src/Tparse/Diagnostic.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Diagnostic.c" -o "$B/o/Tparse_Diagnostic.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Follow.olean" -c "$B/c/Tparse_Follow.c" "src/Tparse/Follow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Follow.c" -o "$B/o/Tparse_Follow.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Adjust.olean" -c "$B/c/Tparse_Adjust.c" "src/Tparse/Adjust.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Adjust.c" -o "$B/o/Tparse_Adjust.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Feed.olean" -c "$B/c/Tparse_Feed.c" "src/Tparse/Feed.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Feed.c" -o "$B/o/Tparse_Feed.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Failures.olean" -c "$B/c/Tparse_Failures.c" "src/Tparse/Failures.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Failures.c" -o "$B/o/Tparse_Failures.o"
"$TC/bin/lean" -R src -o "$B/lean/Tparse/Main.olean" -c "$B/c/Tparse_Main.c" "src/Tparse/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tparse_Main.c" -o "$B/o/Tparse_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Tparse_Types.o" \
  "$B/o/Tparse_JsonLex.o" \
  "$B/o/Tparse_Parser.o" \
  "$B/o/Tparse_Model.o" \
  "$B/o/Tparse_Cells.o" \
  "$B/o/Tparse_Tables.o" \
  "$B/o/Tparse_Runtime.o" \
  "$B/o/Tparse_Cli.o" \
  "$B/o/Tparse_Diagnostic.o" \
  "$B/o/Tparse_Follow.o" \
  "$B/o/Tparse_Adjust.o" \
  "$B/o/Tparse_Feed.o" \
  "$B/o/Tparse_Failures.o" \
  "$B/o/Tparse_Main.o" \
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
