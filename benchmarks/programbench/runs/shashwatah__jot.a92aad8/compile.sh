#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Jot"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Types.olean" -c "$B/c/Jot_Types.c" "src/Jot/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Types.c" -o "$B/o/Jot_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Fs.olean" -c "$B/c/Jot_Fs.c" "src/Jot/Fs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Fs.c" -o "$B/o/Jot_Fs.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Manual.olean" -c "$B/c/Jot_Manual.c" "src/Jot/Manual.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Manual.c" -o "$B/o/Jot_Manual.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Cli.olean" -c "$B/c/Jot_Cli.c" "src/Jot/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Cli.c" -o "$B/o/Jot_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Store.olean" -c "$B/c/Jot_Store.c" "src/Jot/Store.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Store.c" -o "$B/o/Jot_Store.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Vault.olean" -c "$B/c/Jot_Vault.c" "src/Jot/Vault.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Vault.c" -o "$B/o/Jot_Vault.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Items.olean" -c "$B/c/Jot_Items.c" "src/Jot/Items.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Items.c" -o "$B/o/Jot_Items.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Config.olean" -c "$B/c/Jot_Config.c" "src/Jot/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Config.c" -o "$B/o/Jot_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Mutate.olean" -c "$B/c/Jot_Mutate.c" "src/Jot/Mutate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Mutate.c" -o "$B/o/Jot_Mutate.o"
"$TC/bin/lean" -R src -o "$B/lean/Jot/Main.olean" -c "$B/c/Jot_Main.c" "src/Jot/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Jot_Main.c" -o "$B/o/Jot_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Jot_Types.o" \
  "$B/o/Jot_Fs.o" \
  "$B/o/Jot_Manual.o" \
  "$B/o/Jot_Cli.o" \
  "$B/o/Jot_Store.o" \
  "$B/o/Jot_Vault.o" \
  "$B/o/Jot_Items.o" \
  "$B/o/Jot_Config.o" \
  "$B/o/Jot_Mutate.o" \
  "$B/o/Jot_Main.o" \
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
