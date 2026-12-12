#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Reviser"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Types.olean" -c "$B/c/Reviser_Types.c" "src/Reviser/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Types.c" -o "$B/o/Reviser_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Lex.olean" -c "$B/c/Reviser_Lex.c" "src/Reviser/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Lex.c" -o "$B/o/Reviser_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Groups.olean" -c "$B/c/Reviser_Groups.c" "src/Reviser/Groups.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Groups.c" -o "$B/o/Reviser_Groups.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Rewrite.olean" -c "$B/c/Reviser_Rewrite.c" "src/Reviser/Rewrite.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Rewrite.c" -o "$B/o/Reviser_Rewrite.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Platform.olean" -c "$B/c/Reviser_Platform.c" "src/Reviser/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Platform.c" -o "$B/o/Reviser_Platform.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Paths.olean" -c "$B/c/Reviser_Paths.c" "src/Reviser/Paths.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Paths.c" -o "$B/o/Reviser_Paths.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Flags.olean" -c "$B/c/Reviser_Flags.c" "src/Reviser/Flags.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Flags.c" -o "$B/o/Reviser_Flags.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/GoTools.olean" -c "$B/c/Reviser_GoTools.c" "src/Reviser/GoTools.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_GoTools.c" -o "$B/o/Reviser_GoTools.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Engine.olean" -c "$B/c/Reviser_Engine.c" "src/Reviser/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Engine.c" -o "$B/o/Reviser_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Reviser/Main.olean" -c "$B/c/Reviser_Main.c" "src/Reviser/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Reviser_Main.c" -o "$B/o/Reviser_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Reviser_Types.o" \
  "$B/o/Reviser_Lex.o" \
  "$B/o/Reviser_Groups.o" \
  "$B/o/Reviser_Rewrite.o" \
  "$B/o/Reviser_Platform.o" \
  "$B/o/Reviser_Paths.o" \
  "$B/o/Reviser_Flags.o" \
  "$B/o/Reviser_GoTools.o" \
  "$B/o/Reviser_Engine.o" \
  "$B/o/Reviser_Main.o" \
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
