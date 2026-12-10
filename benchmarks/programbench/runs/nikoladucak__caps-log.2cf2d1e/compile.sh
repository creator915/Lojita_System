#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/CapsLog"
mkdir -p "$B/lean/CapsLog/View"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Types.olean" -c "$B/c/CapsLog_Types.c" "src/CapsLog/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Types.c" -o "$B/o/CapsLog_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/View/Model.olean" -c "$B/c/CapsLog_View_Model.c" "src/CapsLog/View/Model.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_View_Model.c" -o "$B/o/CapsLog_View_Model.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/View/Theme.olean" -c "$B/c/CapsLog_View_Theme.c" "src/CapsLog/View/Theme.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_View_Theme.c" -o "$B/o/CapsLog_View_Theme.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/View/Canvas.olean" -c "$B/c/CapsLog_View_Canvas.c" "src/CapsLog/View/Canvas.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_View_Canvas.c" -o "$B/o/CapsLog_View_Canvas.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/View/Calendar.olean" -c "$B/c/CapsLog_View_Calendar.c" "src/CapsLog/View/Calendar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_View_Calendar.c" -o "$B/o/CapsLog_View_Calendar.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/View/Panes.olean" -c "$B/c/CapsLog_View_Panes.c" "src/CapsLog/View/Panes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_View_Panes.c" -o "$B/o/CapsLog_View_Panes.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Runtime.olean" -c "$B/c/CapsLog_Runtime.c" "src/CapsLog/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Runtime.c" -o "$B/o/CapsLog_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Boot.olean" -c "$B/c/CapsLog_Boot.c" "src/CapsLog/Boot.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Boot.c" -o "$B/o/CapsLog_Boot.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Storage.olean" -c "$B/c/CapsLog_Storage.c" "src/CapsLog/Storage.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Storage.c" -o "$B/o/CapsLog_Storage.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Editing.olean" -c "$B/c/CapsLog_Editing.c" "src/CapsLog/Editing.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Editing.c" -o "$B/o/CapsLog_Editing.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Filenames.olean" -c "$B/c/CapsLog_Filenames.c" "src/CapsLog/Filenames.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Filenames.c" -o "$B/o/CapsLog_Filenames.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Crypto.olean" -c "$B/c/CapsLog_Crypto.c" "src/CapsLog/Crypto.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Crypto.c" -o "$B/o/CapsLog_Crypto.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Vault.olean" -c "$B/c/CapsLog_Vault.c" "src/CapsLog/Vault.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Vault.c" -o "$B/o/CapsLog_Vault.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Session.olean" -c "$B/c/CapsLog_Session.c" "src/CapsLog/Session.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Session.c" -o "$B/o/CapsLog_Session.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/View.olean" -c "$B/c/CapsLog_View.c" "src/CapsLog/View.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_View.c" -o "$B/o/CapsLog_View.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Process.olean" -c "$B/c/CapsLog_Process.c" "src/CapsLog/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Process.c" -o "$B/o/CapsLog_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Zone.olean" -c "$B/c/CapsLog_Zone.c" "src/CapsLog/Zone.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Zone.c" -o "$B/o/CapsLog_Zone.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Term.olean" -c "$B/c/CapsLog_Term.c" "src/CapsLog/Term.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Term.c" -o "$B/o/CapsLog_Term.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Driver.olean" -c "$B/c/CapsLog_Driver.c" "src/CapsLog/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Driver.c" -o "$B/o/CapsLog_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Options.olean" -c "$B/c/CapsLog_Options.c" "src/CapsLog/Options.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Options.c" -o "$B/o/CapsLog_Options.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Command.olean" -c "$B/c/CapsLog_Command.c" "src/CapsLog/Command.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Command.c" -o "$B/o/CapsLog_Command.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Main.olean" -c "$B/c/CapsLog_Main.c" "src/CapsLog/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Main.c" -o "$B/o/CapsLog_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/CapsLog_Types.o" \
  "$B/o/CapsLog_View_Model.o" \
  "$B/o/CapsLog_View_Theme.o" \
  "$B/o/CapsLog_View_Canvas.o" \
  "$B/o/CapsLog_View_Calendar.o" \
  "$B/o/CapsLog_View_Panes.o" \
  "$B/o/CapsLog_Runtime.o" \
  "$B/o/CapsLog_Boot.o" \
  "$B/o/CapsLog_Storage.o" \
  "$B/o/CapsLog_Editing.o" \
  "$B/o/CapsLog_Filenames.o" \
  "$B/o/CapsLog_Crypto.o" \
  "$B/o/CapsLog_Vault.o" \
  "$B/o/CapsLog_Session.o" \
  "$B/o/CapsLog_View.o" \
  "$B/o/CapsLog_Process.o" \
  "$B/o/CapsLog_Zone.o" \
  "$B/o/CapsLog_Term.o" \
  "$B/o/CapsLog_Driver.o" \
  "$B/o/CapsLog_Options.o" \
  "$B/o/CapsLog_Command.o" \
  "$B/o/CapsLog_Main.o" \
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
