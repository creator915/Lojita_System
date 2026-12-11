#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Q"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Core.olean" -c "$B/c/Q_Core.c" "src/Q/Core.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Core.c" -o "$B/o/Q_Core.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Numbers.olean" -c "$B/c/Q_Numbers.c" "src/Q/Numbers.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Numbers.c" -o "$B/o/Q_Numbers.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Value.olean" -c "$B/c/Q_Value.c" "src/Q/Value.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Value.c" -o "$B/o/Q_Value.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Regex.olean" -c "$B/c/Q_Regex.c" "src/Q/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Regex.c" -o "$B/o/Q_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Strings.olean" -c "$B/c/Q_Strings.c" "src/Q/Strings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Strings.c" -o "$B/o/Q_Strings.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Lex.olean" -c "$B/c/Q_Lex.c" "src/Q/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Lex.c" -o "$B/o/Q_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Typed.olean" -c "$B/c/Q_Typed.c" "src/Q/Typed.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Typed.c" -o "$B/o/Q_Typed.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Objects.olean" -c "$B/c/Q_Objects.c" "src/Q/Objects.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Objects.c" -o "$B/o/Q_Objects.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Scope.olean" -c "$B/c/Q_Scope.c" "src/Q/Scope.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Scope.c" -o "$B/o/Q_Scope.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Async.olean" -c "$B/c/Q_Async.c" "src/Q/Async.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Async.c" -o "$B/o/Q_Async.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Arrays.olean" -c "$B/c/Q_Arrays.c" "src/Q/Arrays.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Arrays.c" -o "$B/o/Q_Arrays.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Ops.olean" -c "$B/c/Q_Ops.c" "src/Q/Ops.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Ops.c" -o "$B/o/Q_Ops.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Modern.olean" -c "$B/c/Q_Modern.c" "src/Q/Modern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Modern.c" -o "$B/o/Q_Modern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Lib.olean" -c "$B/c/Q_Lib.c" "src/Q/Lib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Lib.c" -o "$B/o/Q_Lib.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/DateMath.olean" -c "$B/c/Q_DateMath.c" "src/Q/DateMath.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_DateMath.c" -o "$B/o/Q_DateMath.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Access.olean" -c "$B/c/Q_Access.c" "src/Q/Access.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Access.c" -o "$B/o/Q_Access.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Parse.olean" -c "$B/c/Q_Parse.c" "src/Q/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Parse.c" -o "$B/o/Q_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Json.olean" -c "$B/c/Q_Json.c" "src/Q/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Json.c" -o "$B/o/Q_Json.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Native.olean" -c "$B/c/Q_Native.c" "src/Q/Native.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Native.c" -o "$B/o/Q_Native.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Binding.olean" -c "$B/c/Q_Binding.c" "src/Q/Binding.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Binding.c" -o "$B/o/Q_Binding.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Cli.olean" -c "$B/c/Q_Cli.c" "src/Q/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Cli.c" -o "$B/o/Q_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Engine.olean" -c "$B/c/Q_Engine.c" "src/Q/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Engine.c" -o "$B/o/Q_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Host.olean" -c "$B/c/Q_Host.c" "src/Q/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Host.c" -o "$B/o/Q_Host.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Repl.olean" -c "$B/c/Q_Repl.c" "src/Q/Repl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Repl.c" -o "$B/o/Q_Repl.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Q/Main.olean" -c "$B/c/Q_Main.c" "src/Q/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Q_Main.c" -o "$B/o/Q_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Q_Core.o" \
  "$B/o/Q_Numbers.o" \
  "$B/o/Q_Value.o" \
  "$B/o/Q_Regex.o" \
  "$B/o/Q_Strings.o" \
  "$B/o/Q_Lex.o" \
  "$B/o/Q_Typed.o" \
  "$B/o/Q_Objects.o" \
  "$B/o/Q_Scope.o" \
  "$B/o/Q_Async.o" \
  "$B/o/Q_Arrays.o" \
  "$B/o/Q_Ops.o" \
  "$B/o/Q_Modern.o" \
  "$B/o/Q_Lib.o" \
  "$B/o/Q_DateMath.o" \
  "$B/o/Q_Access.o" \
  "$B/o/Q_Parse.o" \
  "$B/o/Q_Json.o" \
  "$B/o/Q_Native.o" \
  "$B/o/Q_Binding.o" \
  "$B/o/Q_Cli.o" \
  "$B/o/Q_Engine.o" \
  "$B/o/Q_Host.o" \
  "$B/o/Q_Repl.o" \
  "$B/o/Q_Main.o" \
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
