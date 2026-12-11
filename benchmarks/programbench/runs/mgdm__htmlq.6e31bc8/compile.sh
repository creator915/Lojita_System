#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Htmlq"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Types.olean" -c "$B/c/Htmlq_Types.c" "src/Htmlq/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Types.c" -o "$B/o/Htmlq_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Entities.olean" -c "$B/c/Htmlq_Entities.c" "src/Htmlq/Entities.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Entities.c" -o "$B/o/Htmlq_Entities.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Tokenizer.olean" -c "$B/c/Htmlq_Tokenizer.c" "src/Htmlq/Tokenizer.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Tokenizer.c" -o "$B/o/Htmlq_Tokenizer.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/TreeBuilder.olean" -c "$B/c/Htmlq_TreeBuilder.c" "src/Htmlq/TreeBuilder.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_TreeBuilder.c" -o "$B/o/Htmlq_TreeBuilder.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Formatting.olean" -c "$B/c/Htmlq_Formatting.c" "src/Htmlq/Formatting.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Formatting.c" -o "$B/o/Htmlq_Formatting.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Body.olean" -c "$B/c/Htmlq_Body.c" "src/Htmlq/Body.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Body.c" -o "$B/o/Htmlq_Body.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Context.olean" -c "$B/c/Htmlq_Context.c" "src/Htmlq/Context.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Context.c" -o "$B/o/Htmlq_Context.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Parser.olean" -c "$B/c/Htmlq_Parser.c" "src/Htmlq/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Parser.c" -o "$B/o/Htmlq_Parser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/CssLex.olean" -c "$B/c/Htmlq_CssLex.c" "src/Htmlq/CssLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_CssLex.c" -o "$B/o/Htmlq_CssLex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/CssParse.olean" -c "$B/c/Htmlq_CssParse.c" "src/Htmlq/CssParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_CssParse.c" -o "$B/o/Htmlq_CssParse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Css.olean" -c "$B/c/Htmlq_Css.c" "src/Htmlq/Css.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Css.c" -o "$B/o/Htmlq_Css.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Runtime.olean" -c "$B/c/Htmlq_Runtime.c" "src/Htmlq/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Runtime.c" -o "$B/o/Htmlq_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Render.olean" -c "$B/c/Htmlq_Render.c" "src/Htmlq/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Render.c" -o "$B/o/Htmlq_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Cli.olean" -c "$B/c/Htmlq_Cli.c" "src/Htmlq/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Cli.c" -o "$B/o/Htmlq_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Url.olean" -c "$B/c/Htmlq_Url.c" "src/Htmlq/Url.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Url.c" -o "$B/o/Htmlq_Url.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Traverse.olean" -c "$B/c/Htmlq_Traverse.c" "src/Htmlq/Traverse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Traverse.c" -o "$B/o/Htmlq_Traverse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Htmlq/Main.olean" -c "$B/c/Htmlq_Main.c" "src/Htmlq/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Htmlq_Main.c" -o "$B/o/Htmlq_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Htmlq_Types.o" \
  "$B/o/Htmlq_Entities.o" \
  "$B/o/Htmlq_Tokenizer.o" \
  "$B/o/Htmlq_TreeBuilder.o" \
  "$B/o/Htmlq_Formatting.o" \
  "$B/o/Htmlq_Body.o" \
  "$B/o/Htmlq_Context.o" \
  "$B/o/Htmlq_Parser.o" \
  "$B/o/Htmlq_CssLex.o" \
  "$B/o/Htmlq_CssParse.o" \
  "$B/o/Htmlq_Css.o" \
  "$B/o/Htmlq_Runtime.o" \
  "$B/o/Htmlq_Render.o" \
  "$B/o/Htmlq_Cli.o" \
  "$B/o/Htmlq_Url.o" \
  "$B/o/Htmlq_Traverse.o" \
  "$B/o/Htmlq_Main.o" \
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
