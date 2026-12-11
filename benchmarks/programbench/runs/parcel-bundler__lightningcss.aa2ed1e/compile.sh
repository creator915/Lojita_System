#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Css"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Types.olean" -c "$B/c/Css_Types.c" "src/Css/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Types.c" -o "$B/o/Css_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Value.olean" -c "$B/c/Css_Value.c" "src/Css/Value.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Value.c" -o "$B/o/Css_Value.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Syntax.olean" -c "$B/c/Css_Syntax.c" "src/Css/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Syntax.c" -o "$B/o/Css_Syntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Model.olean" -c "$B/c/Css_Model.c" "src/Css/Model.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Model.c" -o "$B/o/Css_Model.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/At.olean" -c "$B/c/Css_At.c" "src/Css/At.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_At.c" -o "$B/o/Css_At.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Selector.olean" -c "$B/c/Css_Selector.c" "src/Css/Selector.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Selector.c" -o "$B/o/Css_Selector.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Decl.olean" -c "$B/c/Css_Decl.c" "src/Css/Decl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Decl.c" -o "$B/o/Css_Decl.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Modern.olean" -c "$B/c/Css_Modern.c" "src/Css/Modern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Modern.c" -o "$B/o/Css_Modern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Optimize.olean" -c "$B/c/Css_Optimize.c" "src/Css/Optimize.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Optimize.c" -o "$B/o/Css_Optimize.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Hash.olean" -c "$B/c/Css_Hash.c" "src/Css/Hash.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Hash.c" -o "$B/o/Css_Hash.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Scope.olean" -c "$B/c/Css_Scope.c" "src/Css/Scope.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Scope.c" -o "$B/o/Css_Scope.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Print.olean" -c "$B/c/Css_Print.c" "src/Css/Print.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Print.c" -o "$B/o/Css_Print.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Pipeline.olean" -c "$B/c/Css_Pipeline.c" "src/Css/Pipeline.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Pipeline.c" -o "$B/o/Css_Pipeline.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Cli.olean" -c "$B/c/Css_Cli.c" "src/Css/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Cli.c" -o "$B/o/Css_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Files.olean" -c "$B/c/Css_Files.c" "src/Css/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Files.c" -o "$B/o/Css_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Css/Main.olean" -c "$B/c/Css_Main.c" "src/Css/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Css_Main.c" -o "$B/o/Css_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Css_Types.o" \
  "$B/o/Css_Value.o" \
  "$B/o/Css_Syntax.o" \
  "$B/o/Css_Model.o" \
  "$B/o/Css_At.o" \
  "$B/o/Css_Selector.o" \
  "$B/o/Css_Decl.o" \
  "$B/o/Css_Modern.o" \
  "$B/o/Css_Optimize.o" \
  "$B/o/Css_Hash.o" \
  "$B/o/Css_Scope.o" \
  "$B/o/Css_Print.o" \
  "$B/o/Css_Pipeline.o" \
  "$B/o/Css_Cli.o" \
  "$B/o/Css_Files.o" \
  "$B/o/Css_Main.o" \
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
