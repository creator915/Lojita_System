#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Lz"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Types.olean" -c "$B/c/Lz_Types.c" "src/Lz/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Types.c" -o "$B/o/Lz_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Platform.olean" -c "$B/c/Lz_Platform.c" "src/Lz/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Platform.c" -o "$B/o/Lz_Platform.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Files.olean" -c "$B/c/Lz_Files.c" "src/Lz/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Files.c" -o "$B/o/Lz_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Driver.olean" -c "$B/c/Lz_Driver.c" "src/Lz/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Driver.c" -o "$B/o/Lz_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Decode.olean" -c "$B/c/Lz_Decode.c" "src/Lz/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Decode.c" -o "$B/o/Lz_Decode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Args.olean" -c "$B/c/Lz_Args.c" "src/Lz/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Args.c" -o "$B/o/Lz_Args.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Block.olean" -c "$B/c/Lz_Block.c" "src/Lz/Block.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Block.c" -o "$B/o/Lz_Block.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Frame.olean" -c "$B/c/Lz_Frame.c" "src/Lz/Frame.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Frame.c" -o "$B/o/Lz_Frame.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Pool.olean" -c "$B/c/Lz_Pool.c" "src/Lz/Pool.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Pool.c" -o "$B/o/Lz_Pool.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Listing.olean" -c "$B/c/Lz_Listing.c" "src/Lz/Listing.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Listing.c" -o "$B/o/Lz_Listing.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Bench.olean" -c "$B/c/Lz_Bench.c" "src/Lz/Bench.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Bench.c" -o "$B/o/Lz_Bench.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Lz/Main.olean" -c "$B/c/Lz_Main.c" "src/Lz/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Lz_Main.c" -o "$B/o/Lz_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Lz_Types.o" \
  "$B/o/Lz_Platform.o" \
  "$B/o/Lz_Files.o" \
  "$B/o/Lz_Driver.o" \
  "$B/o/Lz_Decode.o" \
  "$B/o/Lz_Args.o" \
  "$B/o/Lz_Block.o" \
  "$B/o/Lz_Frame.o" \
  "$B/o/Lz_Pool.o" \
  "$B/o/Lz_Listing.o" \
  "$B/o/Lz_Bench.o" \
  "$B/o/Lz_Main.o" \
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
