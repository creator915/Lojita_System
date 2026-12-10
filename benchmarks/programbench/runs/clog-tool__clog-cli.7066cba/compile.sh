#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Clog"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Types.olean" -c "$B/c/Clog_Types.c" "src/Clog/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Types.c" -o "$B/o/Clog_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/TextClass.olean" -c "$B/c/Clog_TextClass.c" "src/Clog/TextClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_TextClass.c" -o "$B/o/Clog_TextClass.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Subject.olean" -c "$B/c/Clog_Subject.c" "src/Clog/Subject.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Subject.c" -o "$B/o/Clog_Subject.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Render.olean" -c "$B/c/Clog_Render.c" "src/Clog/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Render.c" -o "$B/o/Clog_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Cli.olean" -c "$B/c/Clog_Cli.c" "src/Clog/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Cli.c" -o "$B/o/Clog_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Platform.olean" -c "$B/c/Clog_Platform.c" "src/Clog/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Platform.c" -o "$B/o/Clog_Platform.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Effects.olean" -c "$B/c/Clog_Effects.c" "src/Clog/Effects.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Effects.c" -o "$B/o/Clog_Effects.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/History.olean" -c "$B/c/Clog_History.c" "src/Clog/History.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_History.c" -o "$B/o/Clog_History.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Config.olean" -c "$B/c/Clog_Config.c" "src/Clog/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Config.c" -o "$B/o/Clog_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Clog/Main.olean" -c "$B/c/Clog_Main.c" "src/Clog/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Clog_Main.c" -o "$B/o/Clog_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Clog_Types.o" \
  "$B/o/Clog_TextClass.o" \
  "$B/o/Clog_Subject.o" \
  "$B/o/Clog_Render.o" \
  "$B/o/Clog_Cli.o" \
  "$B/o/Clog_Platform.o" \
  "$B/o/Clog_Effects.o" \
  "$B/o/Clog_History.o" \
  "$B/o/Clog_Config.o" \
  "$B/o/Clog_Main.o" \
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
