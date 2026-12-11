#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Pig"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Types.olean" -c "$B/c/Pig_Types.c" "src/Pig/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Types.c" -o "$B/o/Pig_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Zopf.olean" -c "$B/c/Pig_Zopf.c" "src/Pig/Zopf.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Zopf.c" -o "$B/o/Pig_Zopf.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Inflate.olean" -c "$B/c/Pig_Inflate.c" "src/Pig/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Inflate.c" -o "$B/o/Pig_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Platform.olean" -c "$B/c/Pig_Platform.c" "src/Pig/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Platform.c" -o "$B/o/Pig_Platform.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Zone.olean" -c "$B/c/Pig_Zone.c" "src/Pig/Zone.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Zone.c" -o "$B/o/Pig_Zone.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Reader.olean" -c "$B/c/Pig_Reader.c" "src/Pig/Reader.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Reader.c" -o "$B/o/Pig_Reader.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Stored.olean" -c "$B/c/Pig_Stored.c" "src/Pig/Stored.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Stored.c" -o "$B/o/Pig_Stored.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Pipe.olean" -c "$B/c/Pig_Pipe.c" "src/Pig/Pipe.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Pipe.c" -o "$B/o/Pig_Pipe.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Files.olean" -c "$B/c/Pig_Files.c" "src/Pig/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Files.c" -o "$B/o/Pig_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Cli.olean" -c "$B/c/Pig_Cli.c" "src/Pig/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Cli.c" -o "$B/o/Pig_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Match.olean" -c "$B/c/Pig_Match.c" "src/Pig/Match.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Match.c" -o "$B/o/Pig_Match.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Trees.olean" -c "$B/c/Pig_Trees.c" "src/Pig/Trees.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Trees.c" -o "$B/o/Pig_Trees.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Encoder.olean" -c "$B/c/Pig_Encoder.c" "src/Pig/Encoder.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Encoder.c" -o "$B/o/Pig_Encoder.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Wrap.olean" -c "$B/c/Pig_Wrap.c" "src/Pig/Wrap.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Wrap.c" -o "$B/o/Pig_Wrap.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Pig/Main.olean" -c "$B/c/Pig_Main.c" "src/Pig/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pig_Main.c" -o "$B/o/Pig_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Pig_Types.o" \
  "$B/o/Pig_Zopf.o" \
  "$B/o/Pig_Inflate.o" \
  "$B/o/Pig_Platform.o" \
  "$B/o/Pig_Zone.o" \
  "$B/o/Pig_Reader.o" \
  "$B/o/Pig_Stored.o" \
  "$B/o/Pig_Pipe.o" \
  "$B/o/Pig_Files.o" \
  "$B/o/Pig_Cli.o" \
  "$B/o/Pig_Match.o" \
  "$B/o/Pig_Trees.o" \
  "$B/o/Pig_Encoder.o" \
  "$B/o/Pig_Wrap.o" \
  "$B/o/Pig_Main.o" \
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
