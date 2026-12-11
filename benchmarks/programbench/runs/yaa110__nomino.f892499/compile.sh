#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Nom"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Types.olean" -c "$B/c/Nom_Types.c" "src/Nom/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Types.c" -o "$B/o/Nom_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Files.olean" -c "$B/c/Nom_Files.c" "src/Nom/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Files.c" -o "$B/o/Nom_Files.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Terminfo.olean" -c "$B/c/Nom_Terminfo.c" "src/Nom/Terminfo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Terminfo.c" -o "$B/o/Nom_Terminfo.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Terminal.olean" -c "$B/c/Nom_Terminal.c" "src/Nom/Terminal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Terminal.c" -o "$B/o/Nom_Terminal.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Walk.olean" -c "$B/c/Nom_Walk.c" "src/Nom/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Walk.c" -o "$B/o/Nom_Walk.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Driver.olean" -c "$B/c/Nom_Driver.c" "src/Nom/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Driver.c" -o "$B/o/Nom_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/CLI.olean" -c "$B/c/Nom_CLI.c" "src/Nom/CLI.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_CLI.c" -o "$B/o/Nom_CLI.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Format.olean" -c "$B/c/Nom_Format.c" "src/Nom/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Format.c" -o "$B/o/Nom_Format.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Unicode.olean" -c "$B/c/Nom_Unicode.c" "src/Nom/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Unicode.c" -o "$B/o/Nom_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/UcdExtra.olean" -c "$B/c/Nom_UcdExtra.c" "src/Nom/UcdExtra.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_UcdExtra.c" -o "$B/o/Nom_UcdExtra.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/RegexChar.olean" -c "$B/c/Nom_RegexChar.c" "src/Nom/RegexChar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_RegexChar.c" -o "$B/o/Nom_RegexChar.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/RegexCode.olean" -c "$B/c/Nom_RegexCode.c" "src/Nom/RegexCode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_RegexCode.c" -o "$B/o/Nom_RegexCode.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Maps.olean" -c "$B/c/Nom_Maps.c" "src/Nom/Maps.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Maps.c" -o "$B/o/Nom_Maps.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/RegexRead.olean" -c "$B/c/Nom_RegexRead.c" "src/Nom/RegexRead.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_RegexRead.c" -o "$B/o/Nom_RegexRead.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/RegexClass.olean" -c "$B/c/Nom_RegexClass.c" "src/Nom/RegexClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_RegexClass.c" -o "$B/o/Nom_RegexClass.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/RegexParse.olean" -c "$B/c/Nom_RegexParse.c" "src/Nom/RegexParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_RegexParse.c" -o "$B/o/Nom_RegexParse.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Table.olean" -c "$B/c/Nom_Table.c" "src/Nom/Table.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Table.c" -o "$B/o/Nom_Table.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Regex.olean" -c "$B/c/Nom_Regex.c" "src/Nom/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Regex.c" -o "$B/o/Nom_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Nom/Main.olean" -c "$B/c/Nom_Main.c" "src/Nom/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Nom_Main.c" -o "$B/o/Nom_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Nom_Types.o" \
  "$B/o/Nom_Files.o" \
  "$B/o/Nom_Terminfo.o" \
  "$B/o/Nom_Terminal.o" \
  "$B/o/Nom_Walk.o" \
  "$B/o/Nom_Driver.o" \
  "$B/o/Nom_CLI.o" \
  "$B/o/Nom_Format.o" \
  "$B/o/Nom_Unicode.o" \
  "$B/o/Nom_UcdExtra.o" \
  "$B/o/Nom_RegexChar.o" \
  "$B/o/Nom_RegexCode.o" \
  "$B/o/Nom_Maps.o" \
  "$B/o/Nom_RegexRead.o" \
  "$B/o/Nom_RegexClass.o" \
  "$B/o/Nom_RegexParse.o" \
  "$B/o/Nom_Table.o" \
  "$B/o/Nom_Regex.o" \
  "$B/o/Nom_Main.o" \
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
