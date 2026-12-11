#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Zox"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Types.olean" -c "$B/c/Zox_Types.c" "src/Zox/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Types.c" -o "$B/o/Zox_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/ShellBase.olean" -c "$B/c/Zox_ShellBase.c" "src/Zox/ShellBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_ShellBase.c" -o "$B/o/Zox_ShellBase.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/ShellSh.olean" -c "$B/c/Zox_ShellSh.c" "src/Zox/ShellSh.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_ShellSh.c" -o "$B/o/Zox_ShellSh.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/CliShape.olean" -c "$B/c/Zox_CliShape.c" "src/Zox/CliShape.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_CliShape.c" -o "$B/o/Zox_CliShape.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Database.olean" -c "$B/c/Zox_Database.c" "src/Zox/Database.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Database.c" -o "$B/o/Zox_Database.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Storage.olean" -c "$B/c/Zox_Storage.c" "src/Zox/Storage.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Storage.c" -o "$B/o/Zox_Storage.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/SearchRank.olean" -c "$B/c/Zox_SearchRank.c" "src/Zox/SearchRank.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_SearchRank.c" -o "$B/o/Zox_SearchRank.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/SearchText.olean" -c "$B/c/Zox_SearchText.c" "src/Zox/SearchText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_SearchText.c" -o "$B/o/Zox_SearchText.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Search.olean" -c "$B/c/Zox_Search.c" "src/Zox/Search.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Search.c" -o "$B/o/Zox_Search.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Modify.olean" -c "$B/c/Zox_Modify.c" "src/Zox/Modify.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Modify.c" -o "$B/o/Zox_Modify.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Picker.olean" -c "$B/c/Zox_Picker.c" "src/Zox/Picker.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Picker.c" -o "$B/o/Zox_Picker.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Interactive.olean" -c "$B/c/Zox_Interactive.c" "src/Zox/Interactive.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Interactive.c" -o "$B/o/Zox_Interactive.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/ShellStructured.olean" -c "$B/c/Zox_ShellStructured.c" "src/Zox/ShellStructured.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_ShellStructured.c" -o "$B/o/Zox_ShellStructured.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Glob.olean" -c "$B/c/Zox_Glob.c" "src/Zox/Glob.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Glob.c" -o "$B/o/Zox_Glob.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Console.olean" -c "$B/c/Zox_Console.c" "src/Zox/Console.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Console.c" -o "$B/o/Zox_Console.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Runtime.olean" -c "$B/c/Zox_Runtime.c" "src/Zox/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Runtime.c" -o "$B/o/Zox_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/ShellExtras.olean" -c "$B/c/Zox_ShellExtras.c" "src/Zox/ShellExtras.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_ShellExtras.c" -o "$B/o/Zox_ShellExtras.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Shell.olean" -c "$B/c/Zox_Shell.c" "src/Zox/Shell.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Shell.c" -o "$B/o/Zox_Shell.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Cli.olean" -c "$B/c/Zox_Cli.c" "src/Zox/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Cli.c" -o "$B/o/Zox_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Zox/Main.olean" -c "$B/c/Zox_Main.c" "src/Zox/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Zox_Main.c" -o "$B/o/Zox_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Zox_Types.o" \
  "$B/o/Zox_ShellBase.o" \
  "$B/o/Zox_ShellSh.o" \
  "$B/o/Zox_CliShape.o" \
  "$B/o/Zox_Database.o" \
  "$B/o/Zox_Storage.o" \
  "$B/o/Zox_SearchRank.o" \
  "$B/o/Zox_SearchText.o" \
  "$B/o/Zox_Search.o" \
  "$B/o/Zox_Modify.o" \
  "$B/o/Zox_Picker.o" \
  "$B/o/Zox_Interactive.o" \
  "$B/o/Zox_ShellStructured.o" \
  "$B/o/Zox_Glob.o" \
  "$B/o/Zox_Console.o" \
  "$B/o/Zox_Runtime.o" \
  "$B/o/Zox_ShellExtras.o" \
  "$B/o/Zox_Shell.o" \
  "$B/o/Zox_Cli.o" \
  "$B/o/Zox_Main.o" \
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
