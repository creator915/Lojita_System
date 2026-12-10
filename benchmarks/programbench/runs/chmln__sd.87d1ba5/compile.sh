#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Sd"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Driver.olean" -c "$B/c/Sd_Driver.c" "src/Sd/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Driver.c" -o "$B/o/Sd_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Types.olean" -c "$B/c/Sd_Types.c" "src/Sd/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Types.c" -o "$B/o/Sd_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/UcdData.olean" -c "$B/c/Sd_UcdData.c" "src/Sd/UcdData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_UcdData.c" -o "$B/o/Sd_UcdData.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Unicode.olean" -c "$B/c/Sd_Unicode.c" "src/Sd/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Unicode.c" -o "$B/o/Sd_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Matcher.olean" -c "$B/c/Sd_Matcher.c" "src/Sd/Matcher.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Matcher.c" -o "$B/o/Sd_Matcher.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Files.olean" -c "$B/c/Sd_Files.c" "src/Sd/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Files.c" -o "$B/o/Sd_Files.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Cli.olean" -c "$B/c/Sd_Cli.c" "src/Sd/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Cli.c" -o "$B/o/Sd_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Literal.olean" -c "$B/c/Sd_Literal.c" "src/Sd/Literal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Literal.c" -o "$B/o/Sd_Literal.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Atom.olean" -c "$B/c/Sd_Atom.c" "src/Sd/Atom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Atom.c" -o "$B/o/Sd_Atom.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Pattern.olean" -c "$B/c/Sd_Pattern.c" "src/Sd/Pattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Pattern.c" -o "$B/o/Sd_Pattern.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Subst.olean" -c "$B/c/Sd_Subst.c" "src/Sd/Subst.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Subst.c" -o "$B/o/Sd_Subst.o"
"$TC/bin/lean" -R src -o "$B/lean/Sd/Main.olean" -c "$B/c/Sd_Main.c" "src/Sd/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sd_Main.c" -o "$B/o/Sd_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Sd_Driver.o" \
  "$B/o/Sd_Types.o" \
  "$B/o/Sd_UcdData.o" \
  "$B/o/Sd_Unicode.o" \
  "$B/o/Sd_Matcher.o" \
  "$B/o/Sd_Files.o" \
  "$B/o/Sd_Cli.o" \
  "$B/o/Sd_Literal.o" \
  "$B/o/Sd_Atom.o" \
  "$B/o/Sd_Pattern.o" \
  "$B/o/Sd_Subst.o" \
  "$B/o/Sd_Main.o" \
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
