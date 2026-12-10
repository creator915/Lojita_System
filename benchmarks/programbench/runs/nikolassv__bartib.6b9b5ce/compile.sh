#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Bartib"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Types.olean" -c "$B/c/Bartib_Types.c" "src/Bartib/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Types.c" -o "$B/o/Bartib_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/SanityOrder.olean" -c "$B/c/Bartib_SanityOrder.c" "src/Bartib/SanityOrder.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_SanityOrder.c" -o "$B/o/Bartib_SanityOrder.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Actions.olean" -c "$B/c/Bartib_Actions.c" "src/Bartib/Actions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Actions.c" -o "$B/o/Bartib_Actions.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Zone.olean" -c "$B/c/Bartib_Zone.c" "src/Bartib/Zone.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Zone.c" -o "$B/o/Bartib_Zone.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Runtime.olean" -c "$B/c/Bartib_Runtime.c" "src/Bartib/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Runtime.c" -o "$B/o/Bartib_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Display.olean" -c "$B/c/Bartib_Display.c" "src/Bartib/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Display.c" -o "$B/o/Bartib_Display.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Help.olean" -c "$B/c/Bartib_Help.c" "src/Bartib/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Help.c" -o "$B/o/Bartib_Help.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Cli.olean" -c "$B/c/Bartib_Cli.c" "src/Bartib/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Cli.c" -o "$B/o/Bartib_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Table.olean" -c "$B/c/Bartib_Table.c" "src/Bartib/Table.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Table.c" -o "$B/o/Bartib_Table.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/LogFormat.olean" -c "$B/c/Bartib_LogFormat.c" "src/Bartib/LogFormat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_LogFormat.c" -o "$B/o/Bartib_LogFormat.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Views.olean" -c "$B/c/Bartib_Views.c" "src/Bartib/Views.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Views.c" -o "$B/o/Bartib_Views.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Reports.olean" -c "$B/c/Bartib_Reports.c" "src/Bartib/Reports.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Reports.c" -o "$B/o/Bartib_Reports.o"
"$TC/bin/lean" -R src -o "$B/lean/Bartib/Main.olean" -c "$B/c/Bartib_Main.c" "src/Bartib/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bartib_Main.c" -o "$B/o/Bartib_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Bartib_Types.o" \
  "$B/o/Bartib_SanityOrder.o" \
  "$B/o/Bartib_Actions.o" \
  "$B/o/Bartib_Zone.o" \
  "$B/o/Bartib_Runtime.o" \
  "$B/o/Bartib_Display.o" \
  "$B/o/Bartib_Help.o" \
  "$B/o/Bartib_Cli.o" \
  "$B/o/Bartib_Table.o" \
  "$B/o/Bartib_LogFormat.o" \
  "$B/o/Bartib_Views.o" \
  "$B/o/Bartib_Reports.o" \
  "$B/o/Bartib_Main.o" \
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
