#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Bahn"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Types.olean" -c "$B/c/Bahn_Types.c" "src/Bahn/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Types.c" -o "$B/o/Bahn_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Host.olean" -c "$B/c/Bahn_Host.c" "src/Bahn/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Host.c" -o "$B/o/Bahn_Host.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Models.olean" -c "$B/c/Bahn_Models.c" "src/Bahn/Models.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Models.c" -o "$B/o/Bahn_Models.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Strings.olean" -c "$B/c/Bahn_Strings.c" "src/Bahn/Strings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Strings.c" -o "$B/o/Bahn_Strings.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Cli.olean" -c "$B/c/Bahn_Cli.c" "src/Bahn/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Cli.c" -o "$B/o/Bahn_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Setup.olean" -c "$B/c/Bahn_Setup.c" "src/Bahn/Setup.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Setup.c" -o "$B/o/Bahn_Setup.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Repo.olean" -c "$B/c/Bahn_Repo.c" "src/Bahn/Repo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Repo.c" -o "$B/o/Bahn_Repo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/WrapText.olean" -c "$B/c/Bahn_WrapText.c" "src/Bahn/WrapText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_WrapText.c" -o "$B/o/Bahn_WrapText.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Graph.olean" -c "$B/c/Bahn_Graph.c" "src/Bahn/Graph.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Graph.c" -o "$B/o/Bahn_Graph.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Format.olean" -c "$B/c/Bahn_Format.c" "src/Bahn/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Format.c" -o "$B/o/Bahn_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Svg.olean" -c "$B/c/Bahn_Svg.c" "src/Bahn/Svg.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Svg.c" -o "$B/o/Bahn_Svg.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Diagram.olean" -c "$B/c/Bahn_Diagram.c" "src/Bahn/Diagram.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Diagram.c" -o "$B/o/Bahn_Diagram.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bahn/Main.olean" -c "$B/c/Bahn_Main.c" "src/Bahn/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bahn_Main.c" -o "$B/o/Bahn_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Bahn_Types.o" \
  "$B/o/Bahn_Host.o" \
  "$B/o/Bahn_Models.o" \
  "$B/o/Bahn_Strings.o" \
  "$B/o/Bahn_Cli.o" \
  "$B/o/Bahn_Setup.o" \
  "$B/o/Bahn_Repo.o" \
  "$B/o/Bahn_WrapText.o" \
  "$B/o/Bahn_Graph.o" \
  "$B/o/Bahn_Format.o" \
  "$B/o/Bahn_Svg.o" \
  "$B/o/Bahn_Diagram.o" \
  "$B/o/Bahn_Main.o" \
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
