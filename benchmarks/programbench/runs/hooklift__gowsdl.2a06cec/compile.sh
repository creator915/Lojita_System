#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ws"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/SystemAccess.olean" -c "$B/c/Ws_SystemAccess.c" "src/Ws/SystemAccess.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_SystemAccess.c" -o "$B/o/Ws_SystemAccess.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Core.olean" -c "$B/c/Ws_Core.c" "src/Ws/Core.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Core.c" -o "$B/o/Ws_Core.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Cli.olean" -c "$B/c/Ws_Cli.c" "src/Ws/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Cli.c" -o "$B/o/Ws_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Xml.olean" -c "$B/c/Ws_Xml.c" "src/Ws/Xml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Xml.c" -o "$B/o/Ws_Xml.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Names.olean" -c "$B/c/Ws_Names.c" "src/Ws/Names.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Names.c" -o "$B/o/Ws_Names.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Schema.olean" -c "$B/c/Ws_Schema.c" "src/Ws/Schema.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Schema.c" -o "$B/o/Ws_Schema.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Location.olean" -c "$B/c/Ws_Location.c" "src/Ws/Location.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Location.c" -o "$B/o/Ws_Location.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Transport.olean" -c "$B/c/Ws_Transport.c" "src/Ws/Transport.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Transport.c" -o "$B/o/Ws_Transport.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Http.olean" -c "$B/c/Ws_Http.c" "src/Ws/Http.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Http.c" -o "$B/o/Ws_Http.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Load.olean" -c "$B/c/Ws_Load.c" "src/Ws/Load.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Load.c" -o "$B/o/Ws_Load.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Ports.olean" -c "$B/c/Ws_Ports.c" "src/Ws/Ports.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Ports.c" -o "$B/o/Ws_Ports.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Server.olean" -c "$B/c/Ws_Server.c" "src/Ws/Server.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Server.c" -o "$B/o/Ws_Server.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Raw.olean" -c "$B/c/Ws_Raw.c" "src/Ws/Raw.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Raw.c" -o "$B/o/Ws_Raw.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Client.olean" -c "$B/c/Ws_Client.c" "src/Ws/Client.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Client.c" -o "$B/o/Ws_Client.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ws/Main.olean" -c "$B/c/Ws_Main.c" "src/Ws/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ws_Main.c" -o "$B/o/Ws_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ws_SystemAccess.o" \
  "$B/o/Ws_Core.o" \
  "$B/o/Ws_Cli.o" \
  "$B/o/Ws_Xml.o" \
  "$B/o/Ws_Names.o" \
  "$B/o/Ws_Schema.o" \
  "$B/o/Ws_Location.o" \
  "$B/o/Ws_Transport.o" \
  "$B/o/Ws_Http.o" \
  "$B/o/Ws_Load.o" \
  "$B/o/Ws_Ports.o" \
  "$B/o/Ws_Server.o" \
  "$B/o/Ws_Raw.o" \
  "$B/o/Ws_Client.o" \
  "$B/o/Ws_Main.o" \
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
