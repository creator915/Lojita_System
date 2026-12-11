#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Caps"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Types.olean" -c "$B/c/Caps_Types.c" "src/Caps/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Types.c" -o "$B/o/Caps_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Notice.olean" -c "$B/c/Caps_Notice.c" "src/Caps/Notice.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Notice.c" -o "$B/o/Caps_Notice.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Runtime.olean" -c "$B/c/Caps_Runtime.c" "src/Caps/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Runtime.c" -o "$B/o/Caps_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Store.olean" -c "$B/c/Caps_Store.c" "src/Caps/Store.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Store.c" -o "$B/o/Caps_Store.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Zone.olean" -c "$B/c/Caps_Zone.c" "src/Caps/Zone.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Zone.c" -o "$B/o/Caps_Zone.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Term.olean" -c "$B/c/Caps_Term.c" "src/Caps/Term.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Term.c" -o "$B/o/Caps_Term.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Crypto.olean" -c "$B/c/Caps_Crypto.c" "src/Caps/Crypto.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Crypto.c" -o "$B/o/Caps_Crypto.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Valid.olean" -c "$B/c/Caps_Valid.c" "src/Caps/Valid.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Valid.c" -o "$B/o/Caps_Valid.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Git.olean" -c "$B/c/Caps_Git.c" "src/Caps/Git.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Git.c" -o "$B/o/Caps_Git.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Password.olean" -c "$B/c/Caps_Password.c" "src/Caps/Password.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Password.c" -o "$B/o/Caps_Password.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/UI.olean" -c "$B/c/Caps_UI.c" "src/Caps/UI.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_UI.c" -o "$B/o/Caps_UI.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Render.olean" -c "$B/c/Caps_Render.c" "src/Caps/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Render.c" -o "$B/o/Caps_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Dates.olean" -c "$B/c/Caps_Dates.c" "src/Caps/Dates.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Dates.c" -o "$B/o/Caps_Dates.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Front.olean" -c "$B/c/Caps_Front.c" "src/Caps/Front.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Front.c" -o "$B/o/Caps_Front.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Cli.olean" -c "$B/c/Caps_Cli.c" "src/Caps/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Cli.c" -o "$B/o/Caps_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Start.olean" -c "$B/c/Caps_Start.c" "src/Caps/Start.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Start.c" -o "$B/o/Caps_Start.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Editor.olean" -c "$B/c/Caps_Editor.c" "src/Caps/Editor.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Editor.c" -o "$B/o/Caps_Editor.o"
"$TC/bin/lean" -R src -o "$B/lean/Caps/Main.olean" -c "$B/c/Caps_Main.c" "src/Caps/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Caps_Main.c" -o "$B/o/Caps_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Caps_Types.o" \
  "$B/o/Caps_Notice.o" \
  "$B/o/Caps_Runtime.o" \
  "$B/o/Caps_Store.o" \
  "$B/o/Caps_Zone.o" \
  "$B/o/Caps_Term.o" \
  "$B/o/Caps_Crypto.o" \
  "$B/o/Caps_Valid.o" \
  "$B/o/Caps_Git.o" \
  "$B/o/Caps_Password.o" \
  "$B/o/Caps_UI.o" \
  "$B/o/Caps_Render.o" \
  "$B/o/Caps_Dates.o" \
  "$B/o/Caps_Front.o" \
  "$B/o/Caps_Cli.o" \
  "$B/o/Caps_Start.o" \
  "$B/o/Caps_Editor.o" \
  "$B/o/Caps_Main.o" \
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
