#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/RichGo"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/RichGo/Types.olean" -c "$B/c/RichGo_Types.c" "src/RichGo/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RichGo_Types.c" -o "$B/o/RichGo_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/RichGo/Host.olean" -c "$B/c/RichGo_Host.c" "src/RichGo/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RichGo_Host.c" -o "$B/o/RichGo_Host.o"
"$TC/bin/lean" -R src -o "$B/lean/RichGo/Stream.olean" -c "$B/c/RichGo_Stream.c" "src/RichGo/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RichGo_Stream.c" -o "$B/o/RichGo_Stream.o"
"$TC/bin/lean" -R src -o "$B/lean/RichGo/Driver.olean" -c "$B/c/RichGo_Driver.c" "src/RichGo/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RichGo_Driver.c" -o "$B/o/RichGo_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/RichGo/Main.olean" -c "$B/c/RichGo_Main.c" "src/RichGo/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/RichGo_Main.c" -o "$B/o/RichGo_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/RichGo_Types.o" \
  "$B/o/RichGo_Host.o" \
  "$B/o/RichGo_Stream.o" \
  "$B/o/RichGo_Driver.o" \
  "$B/o/RichGo_Main.o" \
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
