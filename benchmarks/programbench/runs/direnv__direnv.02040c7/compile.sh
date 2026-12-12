#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Env"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Types.olean" -c "$B/c/Env_Types.c" "src/Env/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Types.c" -o "$B/o/Env_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Messages.olean" -c "$B/c/Env_Messages.c" "src/Env/Messages.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Messages.c" -o "$B/o/Env_Messages.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Config.olean" -c "$B/c/Env_Config.c" "src/Env/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Config.c" -o "$B/o/Env_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Codec.olean" -c "$B/c/Env_Codec.c" "src/Env/Codec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Codec.c" -o "$B/o/Env_Codec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Quote.olean" -c "$B/c/Env_Quote.c" "src/Env/Quote.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Quote.c" -o "$B/o/Env_Quote.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Dotenv.olean" -c "$B/c/Env_Dotenv.c" "src/Env/Dotenv.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Dotenv.c" -o "$B/o/Env_Dotenv.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Zlib.olean" -c "$B/c/Env_Zlib.c" "src/Env/Zlib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Zlib.c" -o "$B/o/Env_Zlib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Dump.olean" -c "$B/c/Env_Dump.c" "src/Env/Dump.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Dump.c" -o "$B/o/Env_Dump.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Rc.olean" -c "$B/c/Env_Rc.c" "src/Env/Rc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Rc.c" -o "$B/o/Env_Rc.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Proc.olean" -c "$B/c/Env_Proc.c" "src/Env/Proc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Proc.c" -o "$B/o/Env_Proc.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Words.olean" -c "$B/c/Env_Words.c" "src/Env/Words.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Words.c" -o "$B/o/Env_Words.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Script.olean" -c "$B/c/Env_Script.c" "src/Env/Script.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Script.c" -o "$B/o/Env_Script.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Fetch.olean" -c "$B/c/Env_Fetch.c" "src/Env/Fetch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Fetch.c" -o "$B/o/Env_Fetch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Load.olean" -c "$B/c/Env_Load.c" "src/Env/Load.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Load.c" -o "$B/o/Env_Load.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Env/Main.olean" -c "$B/c/Env_Main.c" "src/Env/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Env_Main.c" -o "$B/o/Env_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Env_Types.o" \
  "$B/o/Env_Messages.o" \
  "$B/o/Env_Config.o" \
  "$B/o/Env_Codec.o" \
  "$B/o/Env_Quote.o" \
  "$B/o/Env_Dotenv.o" \
  "$B/o/Env_Zlib.o" \
  "$B/o/Env_Dump.o" \
  "$B/o/Env_Rc.o" \
  "$B/o/Env_Proc.o" \
  "$B/o/Env_Words.o" \
  "$B/o/Env_Script.o" \
  "$B/o/Env_Fetch.o" \
  "$B/o/Env_Load.o" \
  "$B/o/Env_Main.o" \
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
