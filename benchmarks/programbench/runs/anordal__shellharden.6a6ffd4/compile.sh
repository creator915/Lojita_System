#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Harden"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Harden/Types.olean" -c "$B/c/Harden_Types.c" "src/Harden/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Harden_Types.c" -o "$B/o/Harden_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Harden/Atoms.olean" -c "$B/c/Harden_Atoms.c" "src/Harden/Atoms.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Harden_Atoms.c" -o "$B/o/Harden_Atoms.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Harden/Cond.olean" -c "$B/c/Harden_Cond.c" "src/Harden/Cond.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Harden_Cond.c" -o "$B/o/Harden_Cond.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Harden/Cli.olean" -c "$B/c/Harden_Cli.c" "src/Harden/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Harden_Cli.c" -o "$B/o/Harden_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Harden/Commands.olean" -c "$B/c/Harden_Commands.c" "src/Harden/Commands.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Harden_Commands.c" -o "$B/o/Harden_Commands.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Harden/Special.olean" -c "$B/c/Harden_Special.c" "src/Harden/Special.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Harden_Special.c" -o "$B/o/Harden_Special.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Harden/Main.olean" -c "$B/c/Harden_Main.c" "src/Harden/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Harden_Main.c" -o "$B/o/Harden_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Harden_Types.o" \
  "$B/o/Harden_Atoms.o" \
  "$B/o/Harden_Cond.o" \
  "$B/o/Harden_Cli.o" \
  "$B/o/Harden_Commands.o" \
  "$B/o/Harden_Special.o" \
  "$B/o/Harden_Main.o" \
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
