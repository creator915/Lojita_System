#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Rip"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Types.olean" -c "$B/c/Rip_Types.c" "src/Rip/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Types.c" -o "$B/o/Rip_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Matcher.olean" -c "$B/c/Rip_Matcher.c" "src/Rip/Matcher.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Matcher.c" -o "$B/o/Rip_Matcher.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Plan.olean" -c "$B/c/Rip_Plan.c" "src/Rip/Plan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Plan.c" -o "$B/o/Rip_Plan.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Properties.olean" -c "$B/c/Rip_Properties.c" "src/Rip/Properties.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Properties.c" -o "$B/o/Rip_Properties.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/CharSet.olean" -c "$B/c/Rip_CharSet.c" "src/Rip/CharSet.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_CharSet.c" -o "$B/o/Rip_CharSet.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Parser.olean" -c "$B/c/Rip_Parser.c" "src/Rip/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Parser.c" -o "$B/o/Rip_Parser.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Ignore.olean" -c "$B/c/Rip_Ignore.c" "src/Rip/Ignore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Ignore.c" -o "$B/o/Rip_Ignore.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Rules.olean" -c "$B/c/Rip_Rules.c" "src/Rip/Rules.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Rules.c" -o "$B/o/Rip_Rules.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Platform.olean" -c "$B/c/Rip_Platform.c" "src/Rip/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Platform.c" -o "$B/o/Rip_Platform.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Files.olean" -c "$B/c/Rip_Files.c" "src/Rip/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Files.c" -o "$B/o/Rip_Files.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Cli.olean" -c "$B/c/Rip_Cli.c" "src/Rip/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Cli.c" -o "$B/o/Rip_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Filter.olean" -c "$B/c/Rip_Filter.c" "src/Rip/Filter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Filter.c" -o "$B/o/Rip_Filter.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Walk.olean" -c "$B/c/Rip_Walk.c" "src/Rip/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Walk.c" -o "$B/o/Rip_Walk.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Install.olean" -c "$B/c/Rip_Install.c" "src/Rip/Install.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Install.c" -o "$B/o/Rip_Install.o"
"$TC/bin/lean" -R src -o "$B/lean/Rip/Main.olean" -c "$B/c/Rip_Main.c" "src/Rip/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rip_Main.c" -o "$B/o/Rip_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Rip_Types.o" \
  "$B/o/Rip_Matcher.o" \
  "$B/o/Rip_Plan.o" \
  "$B/o/Rip_Properties.o" \
  "$B/o/Rip_CharSet.o" \
  "$B/o/Rip_Parser.o" \
  "$B/o/Rip_Ignore.o" \
  "$B/o/Rip_Rules.o" \
  "$B/o/Rip_Platform.o" \
  "$B/o/Rip_Files.o" \
  "$B/o/Rip_Cli.o" \
  "$B/o/Rip_Filter.o" \
  "$B/o/Rip_Walk.o" \
  "$B/o/Rip_Install.o" \
  "$B/o/Rip_Main.o" \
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
