#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/JsV"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Types.olean" -c "$B/c/JsV_Types.c" "src/JsV/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Types.c" -o "$B/o/JsV_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Reference.olean" -c "$B/c/JsV_Reference.c" "src/JsV/Reference.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Reference.c" -o "$B/o/JsV_Reference.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Driver.olean" -c "$B/c/JsV_Driver.c" "src/JsV/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Driver.c" -o "$B/o/JsV_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Unicode.olean" -c "$B/c/JsV_Unicode.c" "src/JsV/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Unicode.c" -o "$B/o/JsV_Unicode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/RegexSyntax.olean" -c "$B/c/JsV_RegexSyntax.c" "src/JsV/RegexSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_RegexSyntax.c" -o "$B/o/JsV_RegexSyntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/RegexMatch.olean" -c "$B/c/JsV_RegexMatch.c" "src/JsV/RegexMatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_RegexMatch.c" -o "$B/o/JsV_RegexMatch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Parse.olean" -c "$B/c/JsV_Parse.c" "src/JsV/Parse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Parse.c" -o "$B/o/JsV_Parse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Cli.olean" -c "$B/c/JsV_Cli.c" "src/JsV/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Cli.c" -o "$B/o/JsV_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Output.olean" -c "$B/c/JsV_Output.c" "src/JsV/Output.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Output.c" -o "$B/o/JsV_Output.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Meta.olean" -c "$B/c/JsV_Meta.c" "src/JsV/Meta.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Meta.c" -o "$B/o/JsV_Meta.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/ScalarFormat.olean" -c "$B/c/JsV_ScalarFormat.c" "src/JsV/ScalarFormat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_ScalarFormat.c" -o "$B/o/JsV_ScalarFormat.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Container.olean" -c "$B/c/JsV_Container.c" "src/JsV/Container.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Container.c" -o "$B/o/JsV_Container.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/NetFormat.olean" -c "$B/c/JsV_NetFormat.c" "src/JsV/NetFormat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_NetFormat.c" -o "$B/o/JsV_NetFormat.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/UriFormat.olean" -c "$B/c/JsV_UriFormat.c" "src/JsV/UriFormat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_UriFormat.c" -o "$B/o/JsV_UriFormat.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Engine.olean" -c "$B/c/JsV_Engine.c" "src/JsV/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Engine.c" -o "$B/o/JsV_Engine.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Scalar.olean" -c "$B/c/JsV_Scalar.c" "src/JsV/Scalar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Scalar.c" -o "$B/o/JsV_Scalar.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Pattern.olean" -c "$B/c/JsV_Pattern.c" "src/JsV/Pattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Pattern.c" -o "$B/o/JsV_Pattern.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Validate.olean" -c "$B/c/JsV_Validate.c" "src/JsV/Validate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Validate.c" -o "$B/o/JsV_Validate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/JsV/Main.olean" -c "$B/c/JsV_Main.c" "src/JsV/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/JsV_Main.c" -o "$B/o/JsV_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/JsV_Types.o" \
  "$B/o/JsV_Reference.o" \
  "$B/o/JsV_Driver.o" \
  "$B/o/JsV_Unicode.o" \
  "$B/o/JsV_RegexSyntax.o" \
  "$B/o/JsV_RegexMatch.o" \
  "$B/o/JsV_Parse.o" \
  "$B/o/JsV_Cli.o" \
  "$B/o/JsV_Output.o" \
  "$B/o/JsV_Meta.o" \
  "$B/o/JsV_ScalarFormat.o" \
  "$B/o/JsV_Container.o" \
  "$B/o/JsV_NetFormat.o" \
  "$B/o/JsV_UriFormat.o" \
  "$B/o/JsV_Engine.o" \
  "$B/o/JsV_Scalar.o" \
  "$B/o/JsV_Pattern.o" \
  "$B/o/JsV_Validate.o" \
  "$B/o/JsV_Main.o" \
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
