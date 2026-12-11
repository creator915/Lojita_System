#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Delta"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Types.olean" -c "$B/c/Delta_Types.c" "src/Delta/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Types.c" -o "$B/o/Delta_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Edits.olean" -c "$B/c/Delta_Edits.c" "src/Delta/Edits.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Edits.c" -o "$B/o/Delta_Edits.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Swatches.olean" -c "$B/c/Delta_Swatches.c" "src/Delta/Swatches.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Swatches.c" -o "$B/o/Delta_Swatches.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Syntax.olean" -c "$B/c/Delta_Syntax.c" "src/Delta/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Syntax.c" -o "$B/o/Delta_Syntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Manual.olean" -c "$B/c/Delta_Manual.c" "src/Delta/Manual.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Manual.c" -o "$B/o/Delta_Manual.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Cli.olean" -c "$B/c/Delta_Cli.c" "src/Delta/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Cli.c" -o "$B/o/Delta_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Runtime.olean" -c "$B/c/Delta_Runtime.c" "src/Delta/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Runtime.c" -o "$B/o/Delta_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Style.olean" -c "$B/c/Delta_Style.c" "src/Delta/Style.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Style.c" -o "$B/o/Delta_Style.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Config.olean" -c "$B/c/Delta_Config.c" "src/Delta/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Config.c" -o "$B/o/Delta_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Body.olean" -c "$B/c/Delta_Body.c" "src/Delta/Body.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Body.c" -o "$B/o/Delta_Body.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Header.olean" -c "$B/c/Delta_Header.c" "src/Delta/Header.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Header.c" -o "$B/o/Delta_Header.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Metadata.olean" -c "$B/c/Delta_Metadata.c" "src/Delta/Metadata.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Metadata.c" -o "$B/o/Delta_Metadata.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Render.olean" -c "$B/c/Delta_Render.c" "src/Delta/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Render.c" -o "$B/o/Delta_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Preview.olean" -c "$B/c/Delta_Preview.c" "src/Delta/Preview.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Preview.c" -o "$B/o/Delta_Preview.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Completion.olean" -c "$B/c/Delta_Completion.c" "src/Delta/Completion.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Completion.c" -o "$B/o/Delta_Completion.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Delta/Main.olean" -c "$B/c/Delta_Main.c" "src/Delta/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Delta_Main.c" -o "$B/o/Delta_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Delta_Types.o" \
  "$B/o/Delta_Edits.o" \
  "$B/o/Delta_Swatches.o" \
  "$B/o/Delta_Syntax.o" \
  "$B/o/Delta_Manual.o" \
  "$B/o/Delta_Cli.o" \
  "$B/o/Delta_Runtime.o" \
  "$B/o/Delta_Style.o" \
  "$B/o/Delta_Config.o" \
  "$B/o/Delta_Body.o" \
  "$B/o/Delta_Header.o" \
  "$B/o/Delta_Metadata.o" \
  "$B/o/Delta_Render.o" \
  "$B/o/Delta_Preview.o" \
  "$B/o/Delta_Completion.o" \
  "$B/o/Delta_Main.o" \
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
