#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Wrap"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Types.olean" -c "$B/c/Wrap_Types.c" "src/Wrap/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Types.c" -o "$B/o/Wrap_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Driver.olean" -c "$B/c/Wrap_Driver.c" "src/Wrap/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Driver.c" -o "$B/o/Wrap_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Syntax.olean" -c "$B/c/Wrap_Syntax.c" "src/Wrap/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Syntax.c" -o "$B/o/Wrap_Syntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Decl.olean" -c "$B/c/Wrap_Decl.c" "src/Wrap/Decl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Decl.c" -o "$B/o/Wrap_Decl.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Expr.olean" -c "$B/c/Wrap_Expr.c" "src/Wrap/Expr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Expr.c" -o "$B/o/Wrap_Expr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Analyze.olean" -c "$B/c/Wrap_Analyze.c" "src/Wrap/Analyze.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Analyze.c" -o "$B/o/Wrap_Analyze.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Packages.olean" -c "$B/c/Wrap_Packages.c" "src/Wrap/Packages.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Packages.c" -o "$B/o/Wrap_Packages.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Profile.olean" -c "$B/c/Wrap_Profile.c" "src/Wrap/Profile.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Profile.c" -o "$B/o/Wrap_Profile.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Flags.olean" -c "$B/c/Wrap_Flags.c" "src/Wrap/Flags.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Flags.c" -o "$B/o/Wrap_Flags.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Config.olean" -c "$B/c/Wrap_Config.c" "src/Wrap/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Config.c" -o "$B/o/Wrap_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Check.olean" -c "$B/c/Wrap_Check.c" "src/Wrap/Check.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Check.c" -o "$B/o/Wrap_Check.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Wrap/Main.olean" -c "$B/c/Wrap_Main.c" "src/Wrap/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Wrap_Main.c" -o "$B/o/Wrap_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Wrap_Types.o" \
  "$B/o/Wrap_Driver.o" \
  "$B/o/Wrap_Syntax.o" \
  "$B/o/Wrap_Decl.o" \
  "$B/o/Wrap_Expr.o" \
  "$B/o/Wrap_Analyze.o" \
  "$B/o/Wrap_Packages.o" \
  "$B/o/Wrap_Profile.o" \
  "$B/o/Wrap_Flags.o" \
  "$B/o/Wrap_Config.o" \
  "$B/o/Wrap_Check.o" \
  "$B/o/Wrap_Main.o" \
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
