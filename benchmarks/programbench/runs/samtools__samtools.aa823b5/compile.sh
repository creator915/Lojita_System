#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Aln"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Core.olean" -c "$B/c/Aln_Core.c" "src/Aln/Core.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Core.c" -o "$B/o/Aln_Core.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Bam.olean" -c "$B/c/Aln_Bam.c" "src/Aln/Bam.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Bam.c" -o "$B/o/Aln_Bam.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Compare.olean" -c "$B/c/Aln_Compare.c" "src/Aln/Compare.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Compare.c" -o "$B/o/Aln_Compare.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Deflate.olean" -c "$B/c/Aln_Deflate.c" "src/Aln/Deflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Deflate.c" -o "$B/o/Aln_Deflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/SamIO.olean" -c "$B/c/Aln_SamIO.c" "src/Aln/SamIO.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_SamIO.c" -o "$B/o/Aln_SamIO.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Usage.olean" -c "$B/c/Aln_Usage.c" "src/Aln/Usage.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Usage.c" -o "$B/o/Aln_Usage.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Filter.olean" -c "$B/c/Aln_Filter.c" "src/Aln/Filter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Filter.c" -o "$B/o/Aln_Filter.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Fa.olean" -c "$B/c/Aln_Fa.c" "src/Aln/Fa.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Fa.c" -o "$B/o/Aln_Fa.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/View.olean" -c "$B/c/Aln_View.c" "src/Aln/View.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_View.c" -o "$B/o/Aln_View.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Order.olean" -c "$B/c/Aln_Order.c" "src/Aln/Order.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Order.c" -o "$B/o/Aln_Order.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Inflate.olean" -c "$B/c/Aln_Inflate.c" "src/Aln/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Inflate.c" -o "$B/o/Aln_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Stats.olean" -c "$B/c/Aln_Stats.c" "src/Aln/Stats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Stats.c" -o "$B/o/Aln_Stats.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Formats.olean" -c "$B/c/Aln_Formats.c" "src/Aln/Formats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Formats.c" -o "$B/o/Aln_Formats.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Mark.olean" -c "$B/c/Aln_Mark.c" "src/Aln/Mark.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Mark.c" -o "$B/o/Aln_Mark.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Export.olean" -c "$B/c/Aln_Export.c" "src/Aln/Export.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Export.c" -o "$B/o/Aln_Export.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Index.olean" -c "$B/c/Aln_Index.c" "src/Aln/Index.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Index.c" -o "$B/o/Aln_Index.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Checksum.olean" -c "$B/c/Aln_Checksum.c" "src/Aln/Checksum.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Checksum.c" -o "$B/o/Aln_Checksum.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Table.olean" -c "$B/c/Aln_Table.c" "src/Aln/Table.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Table.c" -o "$B/o/Aln_Table.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Edit.olean" -c "$B/c/Aln_Edit.c" "src/Aln/Edit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Edit.c" -o "$B/o/Aln_Edit.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Groups.olean" -c "$B/c/Aln_Groups.c" "src/Aln/Groups.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Groups.c" -o "$B/o/Aln_Groups.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Counts.olean" -c "$B/c/Aln_Counts.c" "src/Aln/Counts.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Counts.c" -o "$B/o/Aln_Counts.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Depth.olean" -c "$B/c/Aln_Depth.c" "src/Aln/Depth.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Depth.c" -o "$B/o/Aln_Depth.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Extra.olean" -c "$B/c/Aln_Extra.c" "src/Aln/Extra.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Extra.c" -o "$B/o/Aln_Extra.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Aln/Main.olean" -c "$B/c/Aln_Main.c" "src/Aln/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Aln_Main.c" -o "$B/o/Aln_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Aln_Core.o" \
  "$B/o/Aln_Bam.o" \
  "$B/o/Aln_Compare.o" \
  "$B/o/Aln_Deflate.o" \
  "$B/o/Aln_SamIO.o" \
  "$B/o/Aln_Usage.o" \
  "$B/o/Aln_Filter.o" \
  "$B/o/Aln_Fa.o" \
  "$B/o/Aln_View.o" \
  "$B/o/Aln_Order.o" \
  "$B/o/Aln_Inflate.o" \
  "$B/o/Aln_Stats.o" \
  "$B/o/Aln_Formats.o" \
  "$B/o/Aln_Mark.o" \
  "$B/o/Aln_Export.o" \
  "$B/o/Aln_Index.o" \
  "$B/o/Aln_Checksum.o" \
  "$B/o/Aln_Table.o" \
  "$B/o/Aln_Edit.o" \
  "$B/o/Aln_Groups.o" \
  "$B/o/Aln_Counts.o" \
  "$B/o/Aln_Depth.o" \
  "$B/o/Aln_Extra.o" \
  "$B/o/Aln_Main.o" \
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
