#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Tags"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Types.olean" -c "$B/c/Tags_Types.c" "src/Tags/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Types.c" -o "$B/o/Tags_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Data.olean" -c "$B/c/Tags_Data.c" "src/Tags/Data.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Data.c" -o "$B/o/Tags_Data.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Build.olean" -c "$B/c/Tags_Build.c" "src/Tags/Build.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Build.c" -o "$B/o/Tags_Build.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Registry.olean" -c "$B/c/Tags_Registry.c" "src/Tags/Registry.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Registry.c" -o "$B/o/Tags_Registry.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Config.olean" -c "$B/c/Tags_Config.c" "src/Tags/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Config.c" -o "$B/o/Tags_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Listings.olean" -c "$B/c/Tags_Listings.c" "src/Tags/Listings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Listings.c" -o "$B/o/Tags_Listings.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Render.olean" -c "$B/c/Tags_Render.c" "src/Tags/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Render.c" -o "$B/o/Tags_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Cpp.olean" -c "$B/c/Tags_Cpp.c" "src/Tags/Cpp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Cpp.c" -o "$B/o/Tags_Cpp.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Web.olean" -c "$B/c/Tags_Web.c" "src/Tags/Web.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Web.c" -o "$B/o/Tags_Web.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Py.olean" -c "$B/c/Tags_Py.c" "src/Tags/Py.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Py.c" -o "$B/o/Tags_Py.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Lang.olean" -c "$B/c/Tags_Lang.c" "src/Tags/Lang.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Lang.c" -o "$B/o/Tags_Lang.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Regex.olean" -c "$B/c/Tags_Regex.c" "src/Tags/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Regex.c" -o "$B/o/Tags_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Script.olean" -c "$B/c/Tags_Script.c" "src/Tags/Script.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Script.c" -o "$B/o/Tags_Script.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/More.olean" -c "$B/c/Tags_More.c" "src/Tags/More.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_More.c" -o "$B/o/Tags_More.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Parse.olean" -c "$B/c/Tags_Parse.c" "src/Tags/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Parse.c" -o "$B/o/Tags_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Pseudo.olean" -c "$B/c/Tags_Pseudo.c" "src/Tags/Pseudo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Pseudo.c" -o "$B/o/Tags_Pseudo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Tags/Main.olean" -c "$B/c/Tags_Main.c" "src/Tags/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tags_Main.c" -o "$B/o/Tags_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Tags_Types.o" \
  "$B/o/Tags_Data.o" \
  "$B/o/Tags_Build.o" \
  "$B/o/Tags_Registry.o" \
  "$B/o/Tags_Config.o" \
  "$B/o/Tags_Listings.o" \
  "$B/o/Tags_Render.o" \
  "$B/o/Tags_Cpp.o" \
  "$B/o/Tags_Web.o" \
  "$B/o/Tags_Py.o" \
  "$B/o/Tags_Lang.o" \
  "$B/o/Tags_Regex.o" \
  "$B/o/Tags_Script.o" \
  "$B/o/Tags_More.o" \
  "$B/o/Tags_Parse.o" \
  "$B/o/Tags_Pseudo.o" \
  "$B/o/Tags_Main.o" \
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
