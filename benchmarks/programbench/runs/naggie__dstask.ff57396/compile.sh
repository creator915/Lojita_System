#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ds"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Types.olean" -c "$B/c/Ds_Types.c" "src/Ds/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Types.c" -o "$B/o/Ds_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Info.olean" -c "$B/c/Ds_Info.c" "src/Ds/Info.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Info.c" -o "$B/o/Ds_Info.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Host.olean" -c "$B/c/Ds_Host.c" "src/Ds/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Host.c" -o "$B/o/Ds_Host.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Repo.olean" -c "$B/c/Ds_Repo.c" "src/Ds/Repo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Repo.c" -o "$B/o/Ds_Repo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Dates.olean" -c "$B/c/Ds_Dates.c" "src/Ds/Dates.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Dates.c" -o "$B/o/Ds_Dates.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Query.olean" -c "$B/c/Ds_Query.c" "src/Ds/Query.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Query.c" -o "$B/o/Ds_Query.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Yaml.olean" -c "$B/c/Ds_Yaml.c" "src/Ds/Yaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Yaml.c" -o "$B/o/Ds_Yaml.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Context.olean" -c "$B/c/Ds_Context.c" "src/Ds/Context.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Context.c" -o "$B/o/Ds_Context.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Store.olean" -c "$B/c/Ds_Store.c" "src/Ds/Store.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Store.c" -o "$B/o/Ds_Store.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Render.olean" -c "$B/c/Ds_Render.c" "src/Ds/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Render.c" -o "$B/o/Ds_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Reports.olean" -c "$B/c/Ds_Reports.c" "src/Ds/Reports.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Reports.c" -o "$B/o/Ds_Reports.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Actions.olean" -c "$B/c/Ds_Actions.c" "src/Ds/Actions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Actions.c" -o "$B/o/Ds_Actions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ds/Main.olean" -c "$B/c/Ds_Main.c" "src/Ds/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ds_Main.c" -o "$B/o/Ds_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ds_Types.o" \
  "$B/o/Ds_Info.o" \
  "$B/o/Ds_Host.o" \
  "$B/o/Ds_Repo.o" \
  "$B/o/Ds_Dates.o" \
  "$B/o/Ds_Query.o" \
  "$B/o/Ds_Yaml.o" \
  "$B/o/Ds_Context.o" \
  "$B/o/Ds_Store.o" \
  "$B/o/Ds_Render.o" \
  "$B/o/Ds_Reports.o" \
  "$B/o/Ds_Actions.o" \
  "$B/o/Ds_Main.o" \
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
