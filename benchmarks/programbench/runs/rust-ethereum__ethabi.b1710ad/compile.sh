#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Eth"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Types.olean" -c "$B/c/Eth_Types.c" "src/Eth/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Types.c" -o "$B/o/Eth_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Request.olean" -c "$B/c/Eth_Request.c" "src/Eth/Request.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Request.c" -o "$B/o/Eth_Request.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Driver.olean" -c "$B/c/Eth_Driver.c" "src/Eth/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Driver.c" -o "$B/o/Eth_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Json.olean" -c "$B/c/Eth_Json.c" "src/Eth/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Json.c" -o "$B/o/Eth_Json.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Contract.olean" -c "$B/c/Eth_Contract.c" "src/Eth/Contract.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Contract.c" -o "$B/o/Eth_Contract.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/TypeRead.olean" -c "$B/c/Eth_TypeRead.c" "src/Eth/TypeRead.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_TypeRead.c" -o "$B/o/Eth_TypeRead.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Fields.olean" -c "$B/c/Eth_Fields.c" "src/Eth/Fields.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Fields.c" -o "$B/o/Eth_Fields.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Parse.olean" -c "$B/c/Eth_Parse.c" "src/Eth/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Parse.c" -o "$B/o/Eth_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Codec.olean" -c "$B/c/Eth_Codec.c" "src/Eth/Codec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Codec.c" -o "$B/o/Eth_Codec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Runtime.olean" -c "$B/c/Eth_Runtime.c" "src/Eth/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Runtime.c" -o "$B/o/Eth_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Help.olean" -c "$B/c/Eth_Help.c" "src/Eth/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Help.c" -o "$B/o/Eth_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Cli.olean" -c "$B/c/Eth_Cli.c" "src/Eth/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Cli.c" -o "$B/o/Eth_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Hash.olean" -c "$B/c/Eth_Hash.c" "src/Eth/Hash.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Hash.c" -o "$B/o/Eth_Hash.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Eth/Main.olean" -c "$B/c/Eth_Main.c" "src/Eth/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Eth_Main.c" -o "$B/o/Eth_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Eth_Types.o" \
  "$B/o/Eth_Request.o" \
  "$B/o/Eth_Driver.o" \
  "$B/o/Eth_Json.o" \
  "$B/o/Eth_Contract.o" \
  "$B/o/Eth_TypeRead.o" \
  "$B/o/Eth_Fields.o" \
  "$B/o/Eth_Parse.o" \
  "$B/o/Eth_Codec.o" \
  "$B/o/Eth_Runtime.o" \
  "$B/o/Eth_Help.o" \
  "$B/o/Eth_Cli.o" \
  "$B/o/Eth_Hash.o" \
  "$B/o/Eth_Main.o" \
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
