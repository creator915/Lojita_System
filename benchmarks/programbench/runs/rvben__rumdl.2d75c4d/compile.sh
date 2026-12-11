#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Rum"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Types.olean" -c "$B/c/Rum_Types.c" "src/Rum/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Types.c" -o "$B/o/Rum_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Assets.olean" -c "$B/c/Rum_Assets.c" "src/Rum/Assets.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Assets.c" -o "$B/o/Rum_Assets.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Catalog.olean" -c "$B/c/Rum_Catalog.c" "src/Rum/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Catalog.c" -o "$B/o/Rum_Catalog.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Args.olean" -c "$B/c/Rum_Args.c" "src/Rum/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Args.c" -o "$B/o/Rum_Args.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Convert.olean" -c "$B/c/Rum_Convert.c" "src/Rum/Convert.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Convert.c" -o "$B/o/Rum_Convert.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Config.olean" -c "$B/c/Rum_Config.c" "src/Rum/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Config.c" -o "$B/o/Rum_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Runtime.olean" -c "$B/c/Rum_Runtime.c" "src/Rum/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Runtime.c" -o "$B/o/Rum_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Paths.olean" -c "$B/c/Rum_Paths.c" "src/Rum/Paths.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Paths.c" -o "$B/o/Rum_Paths.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Space.olean" -c "$B/c/Rum_Space.c" "src/Rum/Space.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Space.c" -o "$B/o/Rum_Space.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Headings.olean" -c "$B/c/Rum_Headings.c" "src/Rum/Headings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Headings.c" -o "$B/o/Rum_Headings.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Blocks.olean" -c "$B/c/Rum_Blocks.c" "src/Rum/Blocks.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Blocks.c" -o "$B/o/Rum_Blocks.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Links.olean" -c "$B/c/Rum_Links.c" "src/Rum/Links.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Links.c" -o "$B/o/Rum_Links.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Extras.olean" -c "$B/c/Rum_Extras.c" "src/Rum/Extras.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Extras.c" -o "$B/o/Rum_Extras.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Engine.olean" -c "$B/c/Rum_Engine.c" "src/Rum/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Engine.c" -o "$B/o/Rum_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Output.olean" -c "$B/c/Rum_Output.c" "src/Rum/Output.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Output.c" -o "$B/o/Rum_Output.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Reporter.olean" -c "$B/c/Rum_Reporter.c" "src/Rum/Reporter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Reporter.c" -o "$B/o/Rum_Reporter.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Cache.olean" -c "$B/c/Rum_Cache.c" "src/Rum/Cache.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Cache.c" -o "$B/o/Rum_Cache.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Completions.olean" -c "$B/c/Rum_Completions.c" "src/Rum/Completions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Completions.c" -o "$B/o/Rum_Completions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Server.olean" -c "$B/c/Rum_Server.c" "src/Rum/Server.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Server.c" -o "$B/o/Rum_Server.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Rum/Main.olean" -c "$B/c/Rum_Main.c" "src/Rum/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rum_Main.c" -o "$B/o/Rum_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Rum_Types.o" \
  "$B/o/Rum_Assets.o" \
  "$B/o/Rum_Catalog.o" \
  "$B/o/Rum_Args.o" \
  "$B/o/Rum_Convert.o" \
  "$B/o/Rum_Config.o" \
  "$B/o/Rum_Runtime.o" \
  "$B/o/Rum_Paths.o" \
  "$B/o/Rum_Space.o" \
  "$B/o/Rum_Headings.o" \
  "$B/o/Rum_Blocks.o" \
  "$B/o/Rum_Links.o" \
  "$B/o/Rum_Extras.o" \
  "$B/o/Rum_Engine.o" \
  "$B/o/Rum_Output.o" \
  "$B/o/Rum_Reporter.o" \
  "$B/o/Rum_Cache.o" \
  "$B/o/Rum_Completions.o" \
  "$B/o/Rum_Server.o" \
  "$B/o/Rum_Main.o" \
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
