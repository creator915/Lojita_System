#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Rich"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Types.olean" -c "$B/c/Rich_Types.c" "src/Rich/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Types.c" -o "$B/o/Rich_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Lines.olean" -c "$B/c/Rich_Lines.c" "src/Rich/Lines.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Lines.c" -o "$B/o/Rich_Lines.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Text.olean" -c "$B/c/Rich_Text.c" "src/Rich/Text.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Text.c" -o "$B/o/Rich_Text.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Context.olean" -c "$B/c/Rich_Context.c" "src/Rich/Context.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Context.c" -o "$B/o/Rich_Context.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Summary.olean" -c "$B/c/Rich_Summary.c" "src/Rich/Summary.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Summary.c" -o "$B/o/Rich_Summary.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Spans.olean" -c "$B/c/Rich_Spans.c" "src/Rich/Spans.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Spans.c" -o "$B/o/Rich_Spans.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Stream.olean" -c "$B/c/Rich_Stream.c" "src/Rich/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Stream.c" -o "$B/o/Rich_Stream.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Driver.olean" -c "$B/c/Rich_Driver.c" "src/Rich/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Driver.c" -o "$B/o/Rich_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/UnicodeSets.olean" -c "$B/c/Rich_UnicodeSets.c" "src/Rich/UnicodeSets.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_UnicodeSets.c" -o "$B/o/Rich_UnicodeSets.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Removal.olean" -c "$B/c/Rich_Removal.c" "src/Rich/Removal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Removal.c" -o "$B/o/Rich_Removal.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Prefs.olean" -c "$B/c/Rich_Prefs.c" "src/Rich/Prefs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Prefs.c" -o "$B/o/Rich_Prefs.o"
"$TC/bin/lean" -R src -o "$B/lean/Rich/Main.olean" -c "$B/c/Rich_Main.c" "src/Rich/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rich_Main.c" -o "$B/o/Rich_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Rich_Types.o" \
  "$B/o/Rich_Lines.o" \
  "$B/o/Rich_Text.o" \
  "$B/o/Rich_Context.o" \
  "$B/o/Rich_Summary.o" \
  "$B/o/Rich_Spans.o" \
  "$B/o/Rich_Stream.o" \
  "$B/o/Rich_Driver.o" \
  "$B/o/Rich_UnicodeSets.o" \
  "$B/o/Rich_Removal.o" \
  "$B/o/Rich_Prefs.o" \
  "$B/o/Rich_Main.o" \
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
