#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Bat"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Types.olean" -c "$B/c/Bat_Types.c" "src/Bat/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Types.c" -o "$B/o/Bat_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Catalog.olean" -c "$B/c/Bat_Catalog.c" "src/Bat/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Catalog.c" -o "$B/o/Bat_Catalog.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Cli.olean" -c "$B/c/Bat_Cli.c" "src/Bat/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Cli.c" -o "$B/o/Bat_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Select.olean" -c "$B/c/Bat_Select.c" "src/Bat/Select.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Select.c" -o "$B/o/Bat_Select.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Content.olean" -c "$B/c/Bat_Content.c" "src/Bat/Content.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Content.c" -o "$B/o/Bat_Content.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Layout.olean" -c "$B/c/Bat_Layout.c" "src/Bat/Layout.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Layout.c" -o "$B/o/Bat_Layout.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Palette.olean" -c "$B/c/Bat_Palette.c" "src/Bat/Palette.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Palette.c" -o "$B/o/Bat_Palette.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Engine.olean" -c "$B/c/Bat_Engine.c" "src/Bat/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Engine.c" -o "$B/o/Bat_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Cache.olean" -c "$B/c/Bat_Cache.c" "src/Bat/Cache.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Cache.c" -o "$B/o/Bat_Cache.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Notices.olean" -c "$B/c/Bat_Notices.c" "src/Bat/Notices.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Notices.c" -o "$B/o/Bat_Notices.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Preview.olean" -c "$B/c/Bat_Preview.c" "src/Bat/Preview.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Preview.c" -o "$B/o/Bat_Preview.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Driver.olean" -c "$B/c/Bat_Driver.c" "src/Bat/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Driver.c" -o "$B/o/Bat_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Git.olean" -c "$B/c/Bat_Git.c" "src/Bat/Git.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Git.c" -o "$B/o/Bat_Git.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Pager.olean" -c "$B/c/Bat_Pager.c" "src/Bat/Pager.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Pager.c" -o "$B/o/Bat_Pager.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Bat/Main.olean" -c "$B/c/Bat_Main.c" "src/Bat/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Bat_Main.c" -o "$B/o/Bat_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Bat_Types.o" \
  "$B/o/Bat_Catalog.o" \
  "$B/o/Bat_Cli.o" \
  "$B/o/Bat_Select.o" \
  "$B/o/Bat_Content.o" \
  "$B/o/Bat_Layout.o" \
  "$B/o/Bat_Palette.o" \
  "$B/o/Bat_Engine.o" \
  "$B/o/Bat_Cache.o" \
  "$B/o/Bat_Notices.o" \
  "$B/o/Bat_Preview.o" \
  "$B/o/Bat_Driver.o" \
  "$B/o/Bat_Git.o" \
  "$B/o/Bat_Pager.o" \
  "$B/o/Bat_Main.o" \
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
