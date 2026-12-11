#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Tiny"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Types.olean" -c "$B/c/Tiny_Types.c" "src/Tiny/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Types.c" -o "$B/o/Tiny_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Lex.olean" -c "$B/c/Tiny_Lex.c" "src/Tiny/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Lex.c" -o "$B/o/Tiny_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Runtime.olean" -c "$B/c/Tiny_Runtime.c" "src/Tiny/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Runtime.c" -o "$B/o/Tiny_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Archive.olean" -c "$B/c/Tiny_Archive.c" "src/Tiny/Archive.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Archive.c" -o "$B/o/Tiny_Archive.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Diagnostics.olean" -c "$B/c/Tiny_Diagnostics.c" "src/Tiny/Diagnostics.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Diagnostics.c" -o "$B/o/Tiny_Diagnostics.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Native.olean" -c "$B/c/Tiny_Native.c" "src/Tiny/Native.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Native.c" -o "$B/o/Tiny_Native.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Object.olean" -c "$B/c/Tiny_Object.c" "src/Tiny/Object.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Object.c" -o "$B/o/Tiny_Object.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Options.olean" -c "$B/c/Tiny_Options.c" "src/Tiny/Options.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Options.c" -o "$B/o/Tiny_Options.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Executable.olean" -c "$B/c/Tiny_Executable.c" "src/Tiny/Executable.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Executable.c" -o "$B/o/Tiny_Executable.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Macros.olean" -c "$B/c/Tiny_Macros.c" "src/Tiny/Macros.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Macros.c" -o "$B/o/Tiny_Macros.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Source.olean" -c "$B/c/Tiny_Source.c" "src/Tiny/Source.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Source.c" -o "$B/o/Tiny_Source.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Preprocess.olean" -c "$B/c/Tiny_Preprocess.c" "src/Tiny/Preprocess.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Preprocess.c" -o "$B/o/Tiny_Preprocess.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Link.olean" -c "$B/c/Tiny_Link.c" "src/Tiny/Link.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Link.c" -o "$B/o/Tiny_Link.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tiny/Main.olean" -c "$B/c/Tiny_Main.c" "src/Tiny/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tiny_Main.c" -o "$B/o/Tiny_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Tiny_Types.o" \
  "$B/o/Tiny_Lex.o" \
  "$B/o/Tiny_Runtime.o" \
  "$B/o/Tiny_Archive.o" \
  "$B/o/Tiny_Diagnostics.o" \
  "$B/o/Tiny_Native.o" \
  "$B/o/Tiny_Object.o" \
  "$B/o/Tiny_Options.o" \
  "$B/o/Tiny_Executable.o" \
  "$B/o/Tiny_Macros.o" \
  "$B/o/Tiny_Source.o" \
  "$B/o/Tiny_Preprocess.o" \
  "$B/o/Tiny_Link.o" \
  "$B/o/Tiny_Main.o" \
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
