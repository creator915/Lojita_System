#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Eye"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Zstd.olean" -c "$B/c/Eye_Zstd.c" "src/Eye/Zstd.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Zstd.c" -o "$B/o/Eye_Zstd.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Types.olean" -c "$B/c/Eye_Types.c" "src/Eye/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Types.c" -o "$B/o/Eye_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Format.olean" -c "$B/c/Eye_Format.c" "src/Eye/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Format.c" -o "$B/o/Eye_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Compact.olean" -c "$B/c/Eye_Compact.c" "src/Eye/Compact.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Compact.c" -o "$B/o/Eye_Compact.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Pages.olean" -c "$B/c/Eye_Pages.c" "src/Eye/Pages.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Pages.c" -o "$B/o/Eye_Pages.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Cli.olean" -c "$B/c/Eye_Cli.c" "src/Eye/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Cli.c" -o "$B/o/Eye_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Screen.olean" -c "$B/c/Eye_Screen.c" "src/Eye/Screen.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Screen.c" -o "$B/o/Eye_Screen.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/View.olean" -c "$B/c/Eye_View.c" "src/Eye/View.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_View.c" -o "$B/o/Eye_View.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Info.olean" -c "$B/c/Eye_Info.c" "src/Eye/Info.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Info.c" -o "$B/o/Eye_Info.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Groups.olean" -c "$B/c/Eye_Groups.c" "src/Eye/Groups.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Groups.c" -o "$B/o/Eye_Groups.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Compress.olean" -c "$B/c/Eye_Compress.c" "src/Eye/Compress.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Compress.c" -o "$B/o/Eye_Compress.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Brotli.olean" -c "$B/c/Eye_Brotli.c" "src/Eye/Brotli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Brotli.c" -o "$B/o/Eye_Brotli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Arrow.olean" -c "$B/c/Eye_Arrow.c" "src/Eye/Arrow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Arrow.c" -o "$B/o/Eye_Arrow.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eye/Main.olean" -c "$B/c/Eye_Main.c" "src/Eye/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eye_Main.c" -o "$B/o/Eye_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Eye_Zstd.o" \
  "$B/o/Eye_Types.o" \
  "$B/o/Eye_Format.o" \
  "$B/o/Eye_Compact.o" \
  "$B/o/Eye_Pages.o" \
  "$B/o/Eye_Cli.o" \
  "$B/o/Eye_Screen.o" \
  "$B/o/Eye_View.o" \
  "$B/o/Eye_Info.o" \
  "$B/o/Eye_Groups.o" \
  "$B/o/Eye_Compress.o" \
  "$B/o/Eye_Brotli.o" \
  "$B/o/Eye_Arrow.o" \
  "$B/o/Eye_Main.o" \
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
