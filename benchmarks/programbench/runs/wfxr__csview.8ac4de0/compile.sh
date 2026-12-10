#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/CsView"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Types.olean" -c "$B/c/CsView_Types.c" "src/CsView/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Types.c" -o "$B/o/CsView_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/UnicodeData.olean" -c "$B/c/CsView_UnicodeData.c" "src/CsView/UnicodeData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_UnicodeData.c" -o "$B/o/CsView_UnicodeData.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Runtime.olean" -c "$B/c/CsView_Runtime.c" "src/CsView/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Runtime.c" -o "$B/o/CsView_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Width.olean" -c "$B/c/CsView_Width.c" "src/CsView/Width.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Width.c" -o "$B/o/CsView_Width.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Render.olean" -c "$B/c/CsView_Render.c" "src/CsView/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Render.c" -o "$B/o/CsView_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Csv.olean" -c "$B/c/CsView_Csv.c" "src/CsView/Csv.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Csv.c" -o "$B/o/CsView_Csv.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Cli.olean" -c "$B/c/CsView_Cli.c" "src/CsView/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Cli.c" -o "$B/o/CsView_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Pager.olean" -c "$B/c/CsView_Pager.c" "src/CsView/Pager.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Pager.c" -o "$B/o/CsView_Pager.o"
"$TC/bin/lean" -R src -o "$B/lean/CsView/Main.olean" -c "$B/c/CsView_Main.c" "src/CsView/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CsView_Main.c" -o "$B/o/CsView_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/CsView_Types.o" \
  "$B/o/CsView_UnicodeData.o" \
  "$B/o/CsView_Runtime.o" \
  "$B/o/CsView_Width.o" \
  "$B/o/CsView_Render.o" \
  "$B/o/CsView_Csv.o" \
  "$B/o/CsView_Cli.o" \
  "$B/o/CsView_Pager.o" \
  "$B/o/CsView_Main.o" \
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
