#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Pastel"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Core.olean" -c "$B/c/Pastel_Core.c" "src/Pastel/Core.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Core.c" -o "$B/o/Pastel_Core.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Parser.olean" -c "$B/c/Pastel_Parser.c" "src/Pastel/Parser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Parser.c" -o "$B/o/Pastel_Parser.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Format.olean" -c "$B/c/Pastel_Format.c" "src/Pastel/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Format.c" -o "$B/o/Pastel_Format.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/PickTool.olean" -c "$B/c/Pastel_PickTool.c" "src/Pastel/PickTool.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_PickTool.c" -o "$B/o/Pastel_PickTool.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Args.olean" -c "$B/c/Pastel_Args.c" "src/Pastel/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Args.c" -o "$B/o/Pastel_Args.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Panels.olean" -c "$B/c/Pastel_Panels.c" "src/Pastel/Panels.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Panels.c" -o "$B/o/Pastel_Panels.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/SpacesImpl.olean" -c "$B/c/Pastel_SpacesImpl.c" "src/Pastel/SpacesImpl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_SpacesImpl.c" -o "$B/o/Pastel_SpacesImpl.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Generate.olean" -c "$B/c/Pastel_Generate.c" "src/Pastel/Generate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Generate.c" -o "$B/o/Pastel_Generate.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Transform.olean" -c "$B/c/Pastel_Transform.c" "src/Pastel/Transform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Transform.c" -o "$B/o/Pastel_Transform.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Runtime.olean" -c "$B/c/Pastel_Runtime.c" "src/Pastel/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Runtime.c" -o "$B/o/Pastel_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Names.olean" -c "$B/c/Pastel_Names.c" "src/Pastel/Names.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Names.c" -o "$B/o/Pastel_Names.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Cli.olean" -c "$B/c/Pastel_Cli.c" "src/Pastel/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Cli.c" -o "$B/o/Pastel_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Help.olean" -c "$B/c/Pastel_Help.c" "src/Pastel/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Help.c" -o "$B/o/Pastel_Help.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/View.olean" -c "$B/c/Pastel_View.c" "src/Pastel/View.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_View.c" -o "$B/o/Pastel_View.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Commands.olean" -c "$B/c/Pastel_Commands.c" "src/Pastel/Commands.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Commands.c" -o "$B/o/Pastel_Commands.o"
"$TC/bin/lean" -R src -o "$B/lean/Pastel/Main.olean" -c "$B/c/Pastel_Main.c" "src/Pastel/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pastel_Main.c" -o "$B/o/Pastel_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Pastel_Core.o" \
  "$B/o/Pastel_Parser.o" \
  "$B/o/Pastel_Format.o" \
  "$B/o/Pastel_PickTool.o" \
  "$B/o/Pastel_Args.o" \
  "$B/o/Pastel_Panels.o" \
  "$B/o/Pastel_SpacesImpl.o" \
  "$B/o/Pastel_Generate.o" \
  "$B/o/Pastel_Transform.o" \
  "$B/o/Pastel_Runtime.o" \
  "$B/o/Pastel_Names.o" \
  "$B/o/Pastel_Cli.o" \
  "$B/o/Pastel_Help.o" \
  "$B/o/Pastel_View.o" \
  "$B/o/Pastel_Commands.o" \
  "$B/o/Pastel_Main.o" \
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
