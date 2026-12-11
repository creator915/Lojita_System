#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Bob"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Types.olean" -c "$B/c/Bob_Types.c" "src/Bob/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Types.c" -o "$B/o/Bob_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Number.olean" -c "$B/c/Bob_Number.c" "src/Bob/Number.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Number.c" -o "$B/o/Bob_Number.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Svg.olean" -c "$B/c/Bob_Svg.c" "src/Bob/Svg.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Svg.c" -o "$B/o/Bob_Svg.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Unicode.olean" -c "$B/c/Bob_Unicode.c" "src/Bob/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Unicode.c" -o "$B/o/Bob_Unicode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Input.olean" -c "$B/c/Bob_Input.c" "src/Bob/Input.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Input.c" -o "$B/o/Bob_Input.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Streams.olean" -c "$B/c/Bob_Streams.c" "src/Bob/Streams.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Streams.c" -o "$B/o/Bob_Streams.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Color.olean" -c "$B/c/Bob_Color.c" "src/Bob/Color.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Color.c" -o "$B/o/Bob_Color.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Patterns.olean" -c "$B/c/Bob_Patterns.c" "src/Bob/Patterns.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Patterns.c" -o "$B/o/Bob_Patterns.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Ascii.olean" -c "$B/c/Bob_Ascii.c" "src/Bob/Ascii.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Ascii.c" -o "$B/o/Bob_Ascii.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Geometry.olean" -c "$B/c/Bob_Geometry.c" "src/Bob/Geometry.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Geometry.c" -o "$B/o/Bob_Geometry.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Cli.olean" -c "$B/c/Bob_Cli.c" "src/Bob/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Cli.c" -o "$B/o/Bob_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Diagram.olean" -c "$B/c/Bob_Diagram.c" "src/Bob/Diagram.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Diagram.c" -o "$B/o/Bob_Diagram.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Batch.olean" -c "$B/c/Bob_Batch.c" "src/Bob/Batch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Batch.c" -o "$B/o/Bob_Batch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bob/Main.olean" -c "$B/c/Bob_Main.c" "src/Bob/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bob_Main.c" -o "$B/o/Bob_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Bob_Types.o" \
  "$B/o/Bob_Number.o" \
  "$B/o/Bob_Svg.o" \
  "$B/o/Bob_Unicode.o" \
  "$B/o/Bob_Input.o" \
  "$B/o/Bob_Streams.o" \
  "$B/o/Bob_Color.o" \
  "$B/o/Bob_Patterns.o" \
  "$B/o/Bob_Ascii.o" \
  "$B/o/Bob_Geometry.o" \
  "$B/o/Bob_Cli.o" \
  "$B/o/Bob_Diagram.o" \
  "$B/o/Bob_Batch.o" \
  "$B/o/Bob_Main.o" \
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
