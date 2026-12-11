#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ty"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Types.olean" -c "$B/c/Ty_Types.c" "src/Ty/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Types.c" -o "$B/o/Ty_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Lex.olean" -c "$B/c/Ty_Lex.c" "src/Ty/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Lex.c" -o "$B/o/Ty_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Numeric.olean" -c "$B/c/Ty_Numeric.c" "src/Ty/Numeric.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Numeric.c" -o "$B/o/Ty_Numeric.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Serialize.olean" -c "$B/c/Ty_Serialize.c" "src/Ty/Serialize.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Serialize.c" -o "$B/o/Ty_Serialize.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Formats.olean" -c "$B/c/Ty_Formats.c" "src/Ty/Formats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Formats.c" -o "$B/o/Ty_Formats.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Extras.olean" -c "$B/c/Ty_Extras.c" "src/Ty/Extras.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Extras.c" -o "$B/o/Ty_Extras.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Strings.olean" -c "$B/c/Ty_Strings.c" "src/Ty/Strings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Strings.c" -o "$B/o/Ty_Strings.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Collections.olean" -c "$B/c/Ty_Collections.c" "src/Ty/Collections.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Collections.c" -o "$B/o/Ty_Collections.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Builtins.olean" -c "$B/c/Ty_Builtins.c" "src/Ty/Builtins.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Builtins.c" -o "$B/o/Ty_Builtins.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Markup.olean" -c "$B/c/Ty_Markup.c" "src/Ty/Markup.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Markup.c" -o "$B/o/Ty_Markup.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Eval.olean" -c "$B/c/Ty_Eval.c" "src/Ty/Eval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Eval.c" -o "$B/o/Ty_Eval.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Help.olean" -c "$B/c/Ty_Help.c" "src/Ty/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Help.c" -o "$B/o/Ty_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Completions.olean" -c "$B/c/Ty_Completions.c" "src/Ty/Completions.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Completions.c" -o "$B/o/Ty_Completions.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Meta.olean" -c "$B/c/Ty_Meta.c" "src/Ty/Meta.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Meta.c" -o "$B/o/Ty_Meta.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Document.olean" -c "$B/c/Ty_Document.c" "src/Ty/Document.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Document.c" -o "$B/o/Ty_Document.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Runtime.olean" -c "$B/c/Ty_Runtime.c" "src/Ty/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Runtime.c" -o "$B/o/Ty_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Raster.olean" -c "$B/c/Ty_Raster.c" "src/Ty/Raster.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Raster.c" -o "$B/o/Ty_Raster.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Paper.olean" -c "$B/c/Ty_Paper.c" "src/Ty/Paper.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Paper.c" -o "$B/o/Ty_Paper.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Render.olean" -c "$B/c/Ty_Render.c" "src/Ty/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Render.c" -o "$B/o/Ty_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Cli.olean" -c "$B/c/Ty_Cli.c" "src/Ty/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Cli.c" -o "$B/o/Ty_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Project.olean" -c "$B/c/Ty_Project.c" "src/Ty/Project.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Project.c" -o "$B/o/Ty_Project.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Commands.olean" -c "$B/c/Ty_Commands.c" "src/Ty/Commands.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Commands.c" -o "$B/o/Ty_Commands.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ty/Main.olean" -c "$B/c/Ty_Main.c" "src/Ty/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ty_Main.c" -o "$B/o/Ty_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ty_Types.o" \
  "$B/o/Ty_Lex.o" \
  "$B/o/Ty_Numeric.o" \
  "$B/o/Ty_Serialize.o" \
  "$B/o/Ty_Formats.o" \
  "$B/o/Ty_Extras.o" \
  "$B/o/Ty_Strings.o" \
  "$B/o/Ty_Collections.o" \
  "$B/o/Ty_Builtins.o" \
  "$B/o/Ty_Markup.o" \
  "$B/o/Ty_Eval.o" \
  "$B/o/Ty_Help.o" \
  "$B/o/Ty_Completions.o" \
  "$B/o/Ty_Meta.o" \
  "$B/o/Ty_Document.o" \
  "$B/o/Ty_Runtime.o" \
  "$B/o/Ty_Raster.o" \
  "$B/o/Ty_Paper.o" \
  "$B/o/Ty_Render.o" \
  "$B/o/Ty_Cli.o" \
  "$B/o/Ty_Project.o" \
  "$B/o/Ty_Commands.o" \
  "$B/o/Ty_Main.o" \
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
