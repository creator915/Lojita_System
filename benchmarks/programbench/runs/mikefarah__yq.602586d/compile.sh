#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Yq"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Types.olean" -c "$B/c/Yq_Types.c" "src/Yq/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Types.c" -o "$B/o/Yq_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Expr.olean" -c "$B/c/Yq_Expr.c" "src/Yq/Expr.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Expr.c" -o "$B/o/Yq_Expr.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Driver.olean" -c "$B/c/Yq_Driver.c" "src/Yq/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Driver.c" -o "$B/o/Yq_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Help.olean" -c "$B/c/Yq_Help.c" "src/Yq/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Help.c" -o "$B/o/Yq_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Cli.olean" -c "$B/c/Yq_Cli.c" "src/Yq/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Cli.c" -o "$B/o/Yq_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Syntax.olean" -c "$B/c/Yq_Syntax.c" "src/Yq/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Syntax.c" -o "$B/o/Yq_Syntax.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Eval.olean" -c "$B/c/Yq_Eval.c" "src/Yq/Eval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Eval.c" -o "$B/o/Yq_Eval.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Builtins.olean" -c "$B/c/Yq_Builtins.c" "src/Yq/Builtins.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Builtins.c" -o "$B/o/Yq_Builtins.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Yaml.olean" -c "$B/c/Yq_Yaml.c" "src/Yq/Yaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Yaml.c" -o "$B/o/Yq_Yaml.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Binary64.olean" -c "$B/c/Yq_Binary64.c" "src/Yq/Binary64.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Binary64.c" -o "$B/o/Yq_Binary64.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Json.olean" -c "$B/c/Yq_Json.c" "src/Yq/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Json.c" -o "$B/o/Yq_Json.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/TextFmt.olean" -c "$B/c/Yq_TextFmt.c" "src/Yq/TextFmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_TextFmt.c" -o "$B/o/Yq_TextFmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/OtherFmt.olean" -c "$B/c/Yq_OtherFmt.c" "src/Yq/OtherFmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_OtherFmt.c" -o "$B/o/Yq_OtherFmt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Shell.olean" -c "$B/c/Yq_Shell.c" "src/Yq/Shell.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Shell.c" -o "$B/o/Yq_Shell.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Codec.olean" -c "$B/c/Yq_Codec.c" "src/Yq/Codec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Codec.c" -o "$B/o/Yq_Codec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Context.olean" -c "$B/c/Yq_Context.c" "src/Yq/Context.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Context.c" -o "$B/o/Yq_Context.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Display.olean" -c "$B/c/Yq_Display.c" "src/Yq/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Display.c" -o "$B/o/Yq_Display.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Pipeline.olean" -c "$B/c/Yq_Pipeline.c" "src/Yq/Pipeline.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Pipeline.c" -o "$B/o/Yq_Pipeline.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Completion.olean" -c "$B/c/Yq_Completion.c" "src/Yq/Completion.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Completion.c" -o "$B/o/Yq_Completion.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Launch.olean" -c "$B/c/Yq_Launch.c" "src/Yq/Launch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Launch.c" -o "$B/o/Yq_Launch.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Yq/Main.olean" -c "$B/c/Yq_Main.c" "src/Yq/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yq_Main.c" -o "$B/o/Yq_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Yq_Types.o" \
  "$B/o/Yq_Expr.o" \
  "$B/o/Yq_Driver.o" \
  "$B/o/Yq_Help.o" \
  "$B/o/Yq_Cli.o" \
  "$B/o/Yq_Syntax.o" \
  "$B/o/Yq_Eval.o" \
  "$B/o/Yq_Builtins.o" \
  "$B/o/Yq_Yaml.o" \
  "$B/o/Yq_Binary64.o" \
  "$B/o/Yq_Json.o" \
  "$B/o/Yq_TextFmt.o" \
  "$B/o/Yq_OtherFmt.o" \
  "$B/o/Yq_Shell.o" \
  "$B/o/Yq_Codec.o" \
  "$B/o/Yq_Context.o" \
  "$B/o/Yq_Display.o" \
  "$B/o/Yq_Pipeline.o" \
  "$B/o/Yq_Completion.o" \
  "$B/o/Yq_Launch.o" \
  "$B/o/Yq_Main.o" \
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
