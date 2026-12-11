#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Rhit"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Types.olean" -c "$B/c/Rhit_Types.c" "src/Rhit/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Types.c" -o "$B/o/Rhit_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/RegexCore.olean" -c "$B/c/Rhit_RegexCore.c" "src/Rhit/RegexCore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_RegexCore.c" -o "$B/o/Rhit_RegexCore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Regex.olean" -c "$B/c/Rhit_Regex.c" "src/Rhit/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Regex.c" -o "$B/o/Rhit_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Temporal.olean" -c "$B/c/Rhit_Temporal.c" "src/Rhit/Temporal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Temporal.c" -o "$B/o/Rhit_Temporal.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Filters.olean" -c "$B/c/Rhit_Filters.c" "src/Rhit/Filters.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Filters.c" -o "$B/o/Rhit_Filters.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Load.olean" -c "$B/c/Rhit_Load.c" "src/Rhit/Load.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Load.c" -o "$B/o/Rhit_Load.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Report.olean" -c "$B/c/Rhit_Report.c" "src/Rhit/Report.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Report.c" -o "$B/o/Rhit_Report.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Help.olean" -c "$B/c/Rhit_Help.c" "src/Rhit/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Help.c" -o "$B/o/Rhit_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Cli.olean" -c "$B/c/Rhit_Cli.c" "src/Rhit/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Cli.c" -o "$B/o/Rhit_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Gzip.olean" -c "$B/c/Rhit_Gzip.c" "src/Rhit/Gzip.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Gzip.c" -o "$B/o/Rhit_Gzip.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Log.olean" -c "$B/c/Rhit_Log.c" "src/Rhit/Log.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Log.c" -o "$B/o/Rhit_Log.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Driver.olean" -c "$B/c/Rhit_Driver.c" "src/Rhit/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Driver.c" -o "$B/o/Rhit_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/TableLayout.olean" -c "$B/c/Rhit_TableLayout.c" "src/Rhit/TableLayout.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_TableLayout.c" -o "$B/o/Rhit_TableLayout.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Days.olean" -c "$B/c/Rhit_Days.c" "src/Rhit/Days.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Days.c" -o "$B/o/Rhit_Days.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Trend.olean" -c "$B/c/Rhit_Trend.c" "src/Rhit/Trend.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Trend.c" -o "$B/o/Rhit_Trend.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Hist.olean" -c "$B/c/Rhit_Hist.c" "src/Rhit/Hist.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Hist.c" -o "$B/o/Rhit_Hist.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Tables.olean" -c "$B/c/Rhit_Tables.c" "src/Rhit/Tables.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Tables.c" -o "$B/o/Rhit_Tables.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rhit/Main.olean" -c "$B/c/Rhit_Main.c" "src/Rhit/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rhit_Main.c" -o "$B/o/Rhit_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Rhit_Types.o" \
  "$B/o/Rhit_RegexCore.o" \
  "$B/o/Rhit_Regex.o" \
  "$B/o/Rhit_Temporal.o" \
  "$B/o/Rhit_Filters.o" \
  "$B/o/Rhit_Load.o" \
  "$B/o/Rhit_Report.o" \
  "$B/o/Rhit_Help.o" \
  "$B/o/Rhit_Cli.o" \
  "$B/o/Rhit_Gzip.o" \
  "$B/o/Rhit_Log.o" \
  "$B/o/Rhit_Driver.o" \
  "$B/o/Rhit_TableLayout.o" \
  "$B/o/Rhit_Days.o" \
  "$B/o/Rhit_Trend.o" \
  "$B/o/Rhit_Hist.o" \
  "$B/o/Rhit_Tables.o" \
  "$B/o/Rhit_Main.o" \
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
