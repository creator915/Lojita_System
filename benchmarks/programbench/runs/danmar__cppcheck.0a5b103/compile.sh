#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ck"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Base.olean" -c "$B/c/Ck_Base.c" "src/Ck/Base.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Base.c" -o "$B/o/Ck_Base.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/World.olean" -c "$B/c/Ck_World.c" "src/Ck/World.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_World.c" -o "$B/o/Ck_World.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Driver.olean" -c "$B/c/Ck_Driver.c" "src/Ck/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Driver.c" -o "$B/o/Ck_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Catalog.olean" -c "$B/c/Ck_Catalog.c" "src/Ck/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Catalog.c" -o "$B/o/Ck_Catalog.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Format.olean" -c "$B/c/Ck_Format.c" "src/Ck/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Format.c" -o "$B/o/Ck_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Markup.olean" -c "$B/c/Ck_Markup.c" "src/Ck/Markup.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Markup.c" -o "$B/o/Ck_Markup.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Switch.olean" -c "$B/c/Ck_Switch.c" "src/Ck/Switch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Switch.c" -o "$B/o/Ck_Switch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Lint.olean" -c "$B/c/Ck_Lint.c" "src/Ck/Lint.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Lint.c" -o "$B/o/Ck_Lint.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Import.olean" -c "$B/c/Ck_Import.c" "src/Ck/Import.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Import.c" -o "$B/o/Ck_Import.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Sidecar.olean" -c "$B/c/Ck_Sidecar.c" "src/Ck/Sidecar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Sidecar.c" -o "$B/o/Ck_Sidecar.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Match.olean" -c "$B/c/Ck_Match.c" "src/Ck/Match.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Match.c" -o "$B/o/Ck_Match.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Pre.olean" -c "$B/c/Ck_Pre.c" "src/Ck/Pre.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Pre.c" -o "$B/o/Ck_Pre.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Inputs.olean" -c "$B/c/Ck_Inputs.c" "src/Ck/Inputs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Inputs.c" -o "$B/o/Ck_Inputs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Registry.olean" -c "$B/c/Ck_Registry.c" "src/Ck/Registry.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Registry.c" -o "$B/o/Ck_Registry.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Debug.olean" -c "$B/c/Ck_Debug.c" "src/Ck/Debug.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Debug.c" -o "$B/o/Ck_Debug.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Analyze.olean" -c "$B/c/Ck_Analyze.c" "src/Ck/Analyze.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Analyze.c" -o "$B/o/Ck_Analyze.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Cli.olean" -c "$B/c/Ck_Cli.c" "src/Ck/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Cli.c" -o "$B/o/Ck_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ck/Main.olean" -c "$B/c/Ck_Main.c" "src/Ck/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ck_Main.c" -o "$B/o/Ck_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ck_Base.o" \
  "$B/o/Ck_World.o" \
  "$B/o/Ck_Driver.o" \
  "$B/o/Ck_Catalog.o" \
  "$B/o/Ck_Format.o" \
  "$B/o/Ck_Markup.o" \
  "$B/o/Ck_Switch.o" \
  "$B/o/Ck_Lint.o" \
  "$B/o/Ck_Import.o" \
  "$B/o/Ck_Sidecar.o" \
  "$B/o/Ck_Match.o" \
  "$B/o/Ck_Pre.o" \
  "$B/o/Ck_Inputs.o" \
  "$B/o/Ck_Registry.o" \
  "$B/o/Ck_Debug.o" \
  "$B/o/Ck_Analyze.o" \
  "$B/o/Ck_Cli.o" \
  "$B/o/Ck_Main.o" \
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
