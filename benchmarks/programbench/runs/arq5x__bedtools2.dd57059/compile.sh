#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Bed"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Types.olean" -c "$B/c/Bed_Types.c" "src/Bed/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Types.c" -o "$B/o/Bed_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Help.olean" -c "$B/c/Bed_Help.c" "src/Bed/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Help.c" -o "$B/o/Bed_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Runtime.olean" -c "$B/c/Bed_Runtime.c" "src/Bed/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Runtime.c" -o "$B/o/Bed_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Validate.olean" -c "$B/c/Bed_Validate.c" "src/Bed/Validate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Validate.c" -o "$B/o/Bed_Validate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Checks.olean" -c "$B/c/Bed_Checks.c" "src/Bed/Checks.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Checks.c" -o "$B/o/Bed_Checks.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Inflate.olean" -c "$B/c/Bed_Inflate.c" "src/Bed/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Inflate.c" -o "$B/o/Bed_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Bgz.olean" -c "$B/c/Bed_Bgz.c" "src/Bed/Bgz.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Bgz.c" -o "$B/o/Bed_Bgz.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Deflate.olean" -c "$B/c/Bed_Deflate.c" "src/Bed/Deflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Deflate.c" -o "$B/o/Bed_Deflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Unary.olean" -c "$B/c/Bed_Unary.c" "src/Bed/Unary.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Unary.c" -o "$B/o/Bed_Unary.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/BamData.olean" -c "$B/c/Bed_BamData.c" "src/Bed/BamData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_BamData.c" -o "$B/o/Bed_BamData.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Binary.olean" -c "$B/c/Bed_Binary.c" "src/Bed/Binary.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Binary.c" -o "$B/o/Bed_Binary.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Adapt.olean" -c "$B/c/Bed_Adapt.c" "src/Bed/Adapt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Adapt.c" -o "$B/o/Bed_Adapt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Pairs.olean" -c "$B/c/Bed_Pairs.c" "src/Bed/Pairs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Pairs.c" -o "$B/o/Bed_Pairs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Seq.olean" -c "$B/c/Bed_Seq.c" "src/Bed/Seq.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Seq.c" -o "$B/o/Bed_Seq.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Pair.olean" -c "$B/c/Bed_Pair.c" "src/Bed/Pair.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Pair.c" -o "$B/o/Bed_Pair.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Columns.olean" -c "$B/c/Bed_Columns.c" "src/Bed/Columns.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Columns.c" -o "$B/o/Bed_Columns.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Stats.olean" -c "$B/c/Bed_Stats.c" "src/Bed/Stats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Stats.c" -o "$B/o/Bed_Stats.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Random.olean" -c "$B/c/Bed_Random.c" "src/Bed/Random.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Random.c" -o "$B/o/Bed_Random.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bed/Main.olean" -c "$B/c/Bed_Main.c" "src/Bed/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bed_Main.c" -o "$B/o/Bed_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Bed_Types.o" \
  "$B/o/Bed_Help.o" \
  "$B/o/Bed_Runtime.o" \
  "$B/o/Bed_Validate.o" \
  "$B/o/Bed_Checks.o" \
  "$B/o/Bed_Inflate.o" \
  "$B/o/Bed_Bgz.o" \
  "$B/o/Bed_Deflate.o" \
  "$B/o/Bed_Unary.o" \
  "$B/o/Bed_BamData.o" \
  "$B/o/Bed_Binary.o" \
  "$B/o/Bed_Adapt.o" \
  "$B/o/Bed_Pairs.o" \
  "$B/o/Bed_Seq.o" \
  "$B/o/Bed_Pair.o" \
  "$B/o/Bed_Columns.o" \
  "$B/o/Bed_Stats.o" \
  "$B/o/Bed_Random.o" \
  "$B/o/Bed_Main.o" \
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
