#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Got"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Types.olean" -c "$B/c/Got_Types.c" "src/Got/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Types.c" -o "$B/o/Got_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Lex.olean" -c "$B/c/Got_Lex.c" "src/Got/Lex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Lex.c" -o "$B/o/Got_Lex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Parser.olean" -c "$B/c/Got_Parser.c" "src/Got/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Parser.c" -o "$B/o/Got_Parser.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Format.olean" -c "$B/c/Got_Format.c" "src/Got/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Format.c" -o "$B/o/Got_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Model.olean" -c "$B/c/Got_Model.c" "src/Got/Model.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Model.c" -o "$B/o/Got_Model.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Render.olean" -c "$B/c/Got_Render.c" "src/Got/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Render.c" -o "$B/o/Got_Render.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Json.olean" -c "$B/c/Got_Json.c" "src/Got/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Json.c" -o "$B/o/Got_Json.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Files.olean" -c "$B/c/Got_Files.c" "src/Got/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Files.c" -o "$B/o/Got_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Ollama.olean" -c "$B/c/Got_Ollama.c" "src/Got/Ollama.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Ollama.c" -o "$B/o/Got_Ollama.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Regex.olean" -c "$B/c/Got_Regex.c" "src/Got/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Regex.c" -o "$B/o/Got_Regex.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Custom.olean" -c "$B/c/Got_Custom.c" "src/Got/Custom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Custom.c" -o "$B/o/Got_Custom.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Generate.olean" -c "$B/c/Got_Generate.c" "src/Got/Generate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Generate.c" -o "$B/o/Got_Generate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Flags.olean" -c "$B/c/Got_Flags.c" "src/Got/Flags.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Flags.c" -o "$B/o/Got_Flags.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Got/Main.olean" -c "$B/c/Got_Main.c" "src/Got/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Got_Main.c" -o "$B/o/Got_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Got_Types.o" \
  "$B/o/Got_Lex.o" \
  "$B/o/Got_Parser.o" \
  "$B/o/Got_Format.o" \
  "$B/o/Got_Model.o" \
  "$B/o/Got_Render.o" \
  "$B/o/Got_Json.o" \
  "$B/o/Got_Files.o" \
  "$B/o/Got_Ollama.o" \
  "$B/o/Got_Regex.o" \
  "$B/o/Got_Custom.o" \
  "$B/o/Got_Generate.o" \
  "$B/o/Got_Flags.o" \
  "$B/o/Got_Main.o" \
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
