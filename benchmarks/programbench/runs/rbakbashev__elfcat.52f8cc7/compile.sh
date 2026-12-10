#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Elfcat"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Types.olean" -c "$B/c/Elfcat_Types.c" "src/Elfcat/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Types.c" -o "$B/o/Elfcat_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Parser.olean" -c "$B/c/Elfcat_Parser.c" "src/Elfcat/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Parser.c" -o "$B/o/Elfcat_Parser.o"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Tables.olean" -c "$B/c/Elfcat_Tables.c" "src/Elfcat/Tables.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Tables.c" -o "$B/o/Elfcat_Tables.o"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Dump.olean" -c "$B/c/Elfcat_Dump.c" "src/Elfcat/Dump.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Dump.c" -o "$B/o/Elfcat_Dump.o"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Summary.olean" -c "$B/c/Elfcat_Summary.c" "src/Elfcat/Summary.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Summary.c" -o "$B/o/Elfcat_Summary.o"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Page.olean" -c "$B/c/Elfcat_Page.c" "src/Elfcat/Page.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Page.c" -o "$B/o/Elfcat_Page.o"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Command.olean" -c "$B/c/Elfcat_Command.c" "src/Elfcat/Command.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Command.c" -o "$B/o/Elfcat_Command.o"
"$TC/bin/lean" -R src -o "$B/lean/Elfcat/Main.olean" -c "$B/c/Elfcat_Main.c" "src/Elfcat/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Elfcat_Main.c" -o "$B/o/Elfcat_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Elfcat_Types.o" \
  "$B/o/Elfcat_Parser.o" \
  "$B/o/Elfcat_Tables.o" \
  "$B/o/Elfcat_Dump.o" \
  "$B/o/Elfcat_Summary.o" \
  "$B/o/Elfcat_Page.o" \
  "$B/o/Elfcat_Command.o" \
  "$B/o/Elfcat_Main.o" \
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
