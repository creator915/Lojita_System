#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Tuc"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Types.olean" -c "$B/c/Tuc_Types.c" "src/Tuc/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Types.c" -o "$B/o/Tuc_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Bounds.olean" -c "$B/c/Tuc_Bounds.c" "src/Tuc/Bounds.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Bounds.c" -o "$B/o/Tuc_Bounds.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Cli.olean" -c "$B/c/Tuc_Cli.c" "src/Tuc/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Cli.c" -o "$B/o/Tuc_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexTables.olean" -c "$B/c/Tuc_RegexTables.c" "src/Tuc/RegexTables.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexTables.c" -o "$B/o/Tuc_RegexTables.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexBinary.olean" -c "$B/c/Tuc_RegexBinary.c" "src/Tuc/RegexBinary.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexBinary.c" -o "$B/o/Tuc_RegexBinary.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexBreaks.olean" -c "$B/c/Tuc_RegexBreaks.c" "src/Tuc/RegexBreaks.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexBreaks.c" -o "$B/o/Tuc_RegexBreaks.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexScripts.olean" -c "$B/c/Tuc_RegexScripts.c" "src/Tuc/RegexScripts.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexScripts.c" -o "$B/o/Tuc_RegexScripts.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexUnicode.olean" -c "$B/c/Tuc_RegexUnicode.c" "src/Tuc/RegexUnicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexUnicode.c" -o "$B/o/Tuc_RegexUnicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexVM.olean" -c "$B/c/Tuc_RegexVM.c" "src/Tuc/RegexVM.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexVM.c" -o "$B/o/Tuc_RegexVM.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Split.olean" -c "$B/c/Tuc_Split.c" "src/Tuc/Split.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Split.c" -o "$B/o/Tuc_Split.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Cut.olean" -c "$B/c/Tuc_Cut.c" "src/Tuc/Cut.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Cut.c" -o "$B/o/Tuc_Cut.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Records.olean" -c "$B/c/Tuc_Records.c" "src/Tuc/Records.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Records.c" -o "$B/o/Tuc_Records.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/ByteCut.olean" -c "$B/c/Tuc_ByteCut.c" "src/Tuc/ByteCut.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_ByteCut.c" -o "$B/o/Tuc_ByteCut.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Streams.olean" -c "$B/c/Tuc_Streams.c" "src/Tuc/Streams.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Streams.c" -o "$B/o/Tuc_Streams.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Fixed.olean" -c "$B/c/Tuc_Fixed.c" "src/Tuc/Fixed.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Fixed.c" -o "$B/o/Tuc_Fixed.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Help.olean" -c "$B/c/Tuc_Help.c" "src/Tuc/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Help.c" -o "$B/o/Tuc_Help.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Runtime.olean" -c "$B/c/Tuc_Runtime.c" "src/Tuc/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Runtime.c" -o "$B/o/Tuc_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Pipeline.olean" -c "$B/c/Tuc_Pipeline.c" "src/Tuc/Pipeline.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Pipeline.c" -o "$B/o/Tuc_Pipeline.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexSyntax.olean" -c "$B/c/Tuc_RegexSyntax.c" "src/Tuc/RegexSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexSyntax.c" -o "$B/o/Tuc_RegexSyntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/RegexClass.olean" -c "$B/c/Tuc_RegexClass.c" "src/Tuc/RegexClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_RegexClass.c" -o "$B/o/Tuc_RegexClass.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Regex.olean" -c "$B/c/Tuc_Regex.c" "src/Tuc/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Regex.c" -o "$B/o/Tuc_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Tuc/Main.olean" -c "$B/c/Tuc_Main.c" "src/Tuc/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tuc_Main.c" -o "$B/o/Tuc_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Tuc_Types.o" \
  "$B/o/Tuc_Bounds.o" \
  "$B/o/Tuc_Cli.o" \
  "$B/o/Tuc_RegexTables.o" \
  "$B/o/Tuc_RegexBinary.o" \
  "$B/o/Tuc_RegexBreaks.o" \
  "$B/o/Tuc_RegexScripts.o" \
  "$B/o/Tuc_RegexUnicode.o" \
  "$B/o/Tuc_RegexVM.o" \
  "$B/o/Tuc_Split.o" \
  "$B/o/Tuc_Cut.o" \
  "$B/o/Tuc_Records.o" \
  "$B/o/Tuc_ByteCut.o" \
  "$B/o/Tuc_Streams.o" \
  "$B/o/Tuc_Fixed.o" \
  "$B/o/Tuc_Help.o" \
  "$B/o/Tuc_Runtime.o" \
  "$B/o/Tuc_Pipeline.o" \
  "$B/o/Tuc_RegexSyntax.o" \
  "$B/o/Tuc_RegexClass.o" \
  "$B/o/Tuc_Regex.o" \
  "$B/o/Tuc_Main.o" \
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
