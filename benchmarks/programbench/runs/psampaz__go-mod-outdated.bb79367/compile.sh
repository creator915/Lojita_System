#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Outdated"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Types.olean" -c "$B/c/Outdated_Types.c" "src/Outdated/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Types.c" -o "$B/o/Outdated_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/JsonRead.olean" -c "$B/c/Outdated_JsonRead.c" "src/Outdated/JsonRead.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_JsonRead.c" -o "$B/o/Outdated_JsonRead.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Decode.olean" -c "$B/c/Outdated_Decode.c" "src/Outdated/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Decode.c" -o "$B/o/Outdated_Decode.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Report.olean" -c "$B/c/Outdated_Report.c" "src/Outdated/Report.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Report.c" -o "$B/o/Outdated_Report.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Driver.olean" -c "$B/c/Outdated_Driver.c" "src/Outdated/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Driver.c" -o "$B/o/Outdated_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/WidthData.olean" -c "$B/c/Outdated_WidthData.c" "src/Outdated/WidthData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_WidthData.c" -o "$B/o/Outdated_WidthData.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Width.olean" -c "$B/c/Outdated_Width.c" "src/Outdated/Width.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Width.c" -o "$B/o/Outdated_Width.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Render.olean" -c "$B/c/Outdated_Render.c" "src/Outdated/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Render.c" -o "$B/o/Outdated_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Cli.olean" -c "$B/c/Outdated_Cli.c" "src/Outdated/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Cli.c" -o "$B/o/Outdated_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Time.olean" -c "$B/c/Outdated_Time.c" "src/Outdated/Time.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Time.c" -o "$B/o/Outdated_Time.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Zone.olean" -c "$B/c/Outdated_Zone.c" "src/Outdated/Zone.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Zone.c" -o "$B/o/Outdated_Zone.o"
"$TC/bin/lean" -R src -o "$B/lean/Outdated/Main.olean" -c "$B/c/Outdated_Main.c" "src/Outdated/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Outdated_Main.c" -o "$B/o/Outdated_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Outdated_Types.o" \
  "$B/o/Outdated_JsonRead.o" \
  "$B/o/Outdated_Decode.o" \
  "$B/o/Outdated_Report.o" \
  "$B/o/Outdated_Driver.o" \
  "$B/o/Outdated_WidthData.o" \
  "$B/o/Outdated_Width.o" \
  "$B/o/Outdated_Render.o" \
  "$B/o/Outdated_Cli.o" \
  "$B/o/Outdated_Time.o" \
  "$B/o/Outdated_Zone.o" \
  "$B/o/Outdated_Main.o" \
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
