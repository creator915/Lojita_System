#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Xz"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Types.olean" -c "$B/c/Xz_Types.c" "src/Xz/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Types.c" -o "$B/o/Xz_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Filters.olean" -c "$B/c/Xz_Filters.c" "src/Xz/Filters.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Filters.c" -o "$B/o/Xz_Filters.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Frame.olean" -c "$B/c/Xz_Frame.c" "src/Xz/Frame.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Frame.c" -o "$B/o/Xz_Frame.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Display.olean" -c "$B/c/Xz_Display.c" "src/Xz/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Display.c" -o "$B/o/Xz_Display.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Unpack.olean" -c "$B/c/Xz_Unpack.c" "src/Xz/Unpack.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Unpack.c" -o "$B/o/Xz_Unpack.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Rules.olean" -c "$B/c/Xz_Rules.c" "src/Xz/Rules.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Rules.c" -o "$B/o/Xz_Rules.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Decode.olean" -c "$B/c/Xz_Decode.c" "src/Xz/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Decode.c" -o "$B/o/Xz_Decode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Args.olean" -c "$B/c/Xz_Args.c" "src/Xz/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Args.c" -o "$B/o/Xz_Args.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Listing.olean" -c "$B/c/Xz_Listing.c" "src/Xz/Listing.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Listing.c" -o "$B/o/Xz_Listing.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Runtime.olean" -c "$B/c/Xz_Runtime.c" "src/Xz/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Runtime.c" -o "$B/o/Xz_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Encode.olean" -c "$B/c/Xz_Encode.c" "src/Xz/Encode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Encode.c" -o "$B/o/Xz_Encode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Codecs.olean" -c "$B/c/Xz_Codecs.c" "src/Xz/Codecs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Codecs.c" -o "$B/o/Xz_Codecs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Xz/Main.olean" -c "$B/c/Xz_Main.c" "src/Xz/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xz_Main.c" -o "$B/o/Xz_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Xz_Types.o" \
  "$B/o/Xz_Filters.o" \
  "$B/o/Xz_Frame.o" \
  "$B/o/Xz_Display.o" \
  "$B/o/Xz_Unpack.o" \
  "$B/o/Xz_Rules.o" \
  "$B/o/Xz_Decode.o" \
  "$B/o/Xz_Args.o" \
  "$B/o/Xz_Listing.o" \
  "$B/o/Xz_Runtime.o" \
  "$B/o/Xz_Encode.o" \
  "$B/o/Xz_Codecs.o" \
  "$B/o/Xz_Main.o" \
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
