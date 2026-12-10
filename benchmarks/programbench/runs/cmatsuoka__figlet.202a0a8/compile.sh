#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Fig"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Types.olean" -c "$B/c/Fig_Types.c" "src/Fig/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Types.c" -o "$B/o/Fig_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Control.olean" -c "$B/c/Fig_Control.c" "src/Fig/Control.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Control.c" -o "$B/o/Fig_Control.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Decode.olean" -c "$B/c/Fig_Decode.c" "src/Fig/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Decode.c" -o "$B/o/Fig_Decode.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Compose.olean" -c "$B/c/Fig_Compose.c" "src/Fig/Compose.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Compose.c" -o "$B/o/Fig_Compose.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Lines.olean" -c "$B/c/Fig_Lines.c" "src/Fig/Lines.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Lines.c" -o "$B/o/Fig_Lines.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Flow.olean" -c "$B/c/Fig_Flow.c" "src/Fig/Flow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Flow.c" -o "$B/o/Fig_Flow.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Runtime.olean" -c "$B/c/Fig_Runtime.c" "src/Fig/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Runtime.c" -o "$B/o/Fig_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Archive.olean" -c "$B/c/Fig_Archive.c" "src/Fig/Archive.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Archive.c" -o "$B/o/Fig_Archive.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Cli.olean" -c "$B/c/Fig_Cli.c" "src/Fig/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Cli.c" -o "$B/o/Fig_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/FontParse.olean" -c "$B/c/Fig_FontParse.c" "src/Fig/FontParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_FontParse.c" -o "$B/o/Fig_FontParse.o"
"$TC/bin/lean" -R src -o "$B/lean/Fig/Main.olean" -c "$B/c/Fig_Main.c" "src/Fig/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fig_Main.c" -o "$B/o/Fig_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Fig_Types.o" \
  "$B/o/Fig_Control.o" \
  "$B/o/Fig_Decode.o" \
  "$B/o/Fig_Compose.o" \
  "$B/o/Fig_Lines.o" \
  "$B/o/Fig_Flow.o" \
  "$B/o/Fig_Runtime.o" \
  "$B/o/Fig_Archive.o" \
  "$B/o/Fig_Cli.o" \
  "$B/o/Fig_FontParse.o" \
  "$B/o/Fig_Main.o" \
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
