#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Mill"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Types.olean" -c "$B/c/Mill_Types.c" "src/Mill/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Types.c" -o "$B/o/Mill_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Regex.olean" -c "$B/c/Mill_Regex.c" "src/Mill/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Regex.c" -o "$B/o/Mill_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Color.olean" -c "$B/c/Mill_Color.c" "src/Mill/Color.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Color.c" -o "$B/o/Mill_Color.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Json.olean" -c "$B/c/Mill_Json.c" "src/Mill/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Json.c" -o "$B/o/Mill_Json.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/More.olean" -c "$B/c/Mill_More.c" "src/Mill/More.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_More.c" -o "$B/o/Mill_More.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Dates.olean" -c "$B/c/Mill_Dates.c" "src/Mill/Dates.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Dates.c" -o "$B/o/Mill_Dates.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Manual.olean" -c "$B/c/Mill_Manual.c" "src/Mill/Manual.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Manual.c" -o "$B/o/Mill_Manual.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Dsl.olean" -c "$B/c/Mill_Dsl.c" "src/Mill/Dsl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Dsl.c" -o "$B/o/Mill_Dsl.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Table.olean" -c "$B/c/Mill_Table.c" "src/Mill/Table.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Table.c" -o "$B/o/Mill_Table.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Formats.olean" -c "$B/c/Mill_Formats.c" "src/Mill/Formats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Formats.c" -o "$B/o/Mill_Formats.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Runtime.olean" -c "$B/c/Mill_Runtime.c" "src/Mill/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Runtime.c" -o "$B/o/Mill_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Help.olean" -c "$B/c/Mill_Help.c" "src/Mill/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Help.c" -o "$B/o/Mill_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Cli.olean" -c "$B/c/Mill_Cli.c" "src/Mill/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Cli.c" -o "$B/o/Mill_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Aux.olean" -c "$B/c/Mill_Aux.c" "src/Mill/Aux.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Aux.c" -o "$B/o/Mill_Aux.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Inflate.olean" -c "$B/c/Mill_Inflate.c" "src/Mill/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Inflate.c" -o "$B/o/Mill_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Basic.olean" -c "$B/c/Mill_Basic.c" "src/Mill/Basic.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Basic.c" -o "$B/o/Mill_Basic.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Stats.olean" -c "$B/c/Mill_Stats.c" "src/Mill/Stats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Stats.c" -o "$B/o/Mill_Stats.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Engine.olean" -c "$B/c/Mill_Engine.c" "src/Mill/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Engine.c" -o "$B/o/Mill_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Mill/Main.olean" -c "$B/c/Mill_Main.c" "src/Mill/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Mill_Main.c" -o "$B/o/Mill_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Mill_Types.o" \
  "$B/o/Mill_Regex.o" \
  "$B/o/Mill_Color.o" \
  "$B/o/Mill_Json.o" \
  "$B/o/Mill_More.o" \
  "$B/o/Mill_Dates.o" \
  "$B/o/Mill_Manual.o" \
  "$B/o/Mill_Dsl.o" \
  "$B/o/Mill_Table.o" \
  "$B/o/Mill_Formats.o" \
  "$B/o/Mill_Runtime.o" \
  "$B/o/Mill_Help.o" \
  "$B/o/Mill_Cli.o" \
  "$B/o/Mill_Aux.o" \
  "$B/o/Mill_Inflate.o" \
  "$B/o/Mill_Basic.o" \
  "$B/o/Mill_Stats.o" \
  "$B/o/Mill_Engine.o" \
  "$B/o/Mill_Main.o" \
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
