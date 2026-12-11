#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ag"
mkdir -p "$B/lean/Ag/Compressed"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Types.olean" -c "$B/c/Ag_Types.c" "src/Ag/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Types.c" -o "$B/o/Ag_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Compressed/Codes.olean" -c "$B/c/Ag_Compressed_Codes.c" "src/Ag/Compressed/Codes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Compressed_Codes.c" -o "$B/o/Ag_Compressed_Codes.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Compressed/Inflate.olean" -c "$B/c/Ag_Compressed_Inflate.c" "src/Ag/Compressed/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Compressed_Inflate.c" -o "$B/o/Ag_Compressed_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Messages.olean" -c "$B/c/Ag_Messages.c" "src/Ag/Messages.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Messages.c" -o "$B/o/Ag_Messages.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Runtime.olean" -c "$B/c/Ag_Runtime.c" "src/Ag/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Runtime.c" -o "$B/o/Ag_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Stream.olean" -c "$B/c/Ag_Stream.c" "src/Ag/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Stream.c" -o "$B/o/Ag_Stream.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Pager.olean" -c "$B/c/Ag_Pager.c" "src/Ag/Pager.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Pager.c" -o "$B/o/Ag_Pager.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Trace.olean" -c "$B/c/Ag_Trace.c" "src/Ag/Trace.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Trace.c" -o "$B/o/Ag_Trace.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Debug.olean" -c "$B/c/Ag_Debug.c" "src/Ag/Debug.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Debug.c" -o "$B/o/Ag_Debug.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Driver.olean" -c "$B/c/Ag_Driver.c" "src/Ag/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Driver.c" -o "$B/o/Ag_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Compressed.olean" -c "$B/c/Ag_Compressed.c" "src/Ag/Compressed.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Compressed.c" -o "$B/o/Ag_Compressed.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Ignore.olean" -c "$B/c/Ag_Ignore.c" "src/Ag/Ignore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Ignore.c" -o "$B/o/Ag_Ignore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexBase.olean" -c "$B/c/Ag_RegexBase.c" "src/Ag/RegexBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexBase.c" -o "$B/o/Ag_RegexBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Xz.olean" -c "$B/c/Ag_Xz.c" "src/Ag/Xz.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Xz.c" -o "$B/o/Ag_Xz.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexMatch.olean" -c "$B/c/Ag_RegexMatch.c" "src/Ag/RegexMatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexMatch.c" -o "$B/o/Ag_RegexMatch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Render.olean" -c "$B/c/Ag_Render.c" "src/Ag/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Render.c" -o "$B/o/Ag_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexLex.olean" -c "$B/c/Ag_RegexLex.c" "src/Ag/RegexLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexLex.c" -o "$B/o/Ag_RegexLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/RegexParse.olean" -c "$B/c/Ag_RegexParse.c" "src/Ag/RegexParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_RegexParse.c" -o "$B/o/Ag_RegexParse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Cli.olean" -c "$B/c/Ag_Cli.c" "src/Ag/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Cli.c" -o "$B/o/Ag_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Pattern.olean" -c "$B/c/Ag_Pattern.c" "src/Ag/Pattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Pattern.c" -o "$B/o/Ag_Pattern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Walk.olean" -c "$B/c/Ag_Walk.c" "src/Ag/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Walk.c" -o "$B/o/Ag_Walk.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ag/Main.olean" -c "$B/c/Ag_Main.c" "src/Ag/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ag_Main.c" -o "$B/o/Ag_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ag_Types.o" \
  "$B/o/Ag_Compressed_Codes.o" \
  "$B/o/Ag_Compressed_Inflate.o" \
  "$B/o/Ag_Messages.o" \
  "$B/o/Ag_Runtime.o" \
  "$B/o/Ag_Stream.o" \
  "$B/o/Ag_Pager.o" \
  "$B/o/Ag_Trace.o" \
  "$B/o/Ag_Debug.o" \
  "$B/o/Ag_Driver.o" \
  "$B/o/Ag_Compressed.o" \
  "$B/o/Ag_Ignore.o" \
  "$B/o/Ag_RegexBase.o" \
  "$B/o/Ag_Xz.o" \
  "$B/o/Ag_RegexMatch.o" \
  "$B/o/Ag_Render.o" \
  "$B/o/Ag_RegexLex.o" \
  "$B/o/Ag_RegexParse.o" \
  "$B/o/Ag_Cli.o" \
  "$B/o/Ag_Pattern.o" \
  "$B/o/Ag_Walk.o" \
  "$B/o/Ag_Main.o" \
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
