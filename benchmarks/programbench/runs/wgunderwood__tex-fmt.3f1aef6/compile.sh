#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Tex"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Types.olean" -c "$B/c/Tex_Types.c" "src/Tex/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Types.c" -o "$B/o/Tex_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Runtime.olean" -c "$B/c/Tex_Runtime.c" "src/Tex/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Runtime.c" -o "$B/o/Tex_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Settings.olean" -c "$B/c/Tex_Settings.c" "src/Tex/Settings.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Settings.c" -o "$B/o/Tex_Settings.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/LayoutLex.olean" -c "$B/c/Tex_LayoutLex.c" "src/Tex/LayoutLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_LayoutLex.c" -o "$B/o/Tex_LayoutLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Docs.olean" -c "$B/c/Tex_Docs.c" "src/Tex/Docs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Docs.c" -o "$B/o/Tex_Docs.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Service.olean" -c "$B/c/Tex_Service.c" "src/Tex/Service.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Service.c" -o "$B/o/Tex_Service.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Dispatch.olean" -c "$B/c/Tex_Dispatch.c" "src/Tex/Dispatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Dispatch.c" -o "$B/o/Tex_Dispatch.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Paths.olean" -c "$B/c/Tex_Paths.c" "src/Tex/Paths.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Paths.c" -o "$B/o/Tex_Paths.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Cli.olean" -c "$B/c/Tex_Cli.c" "src/Tex/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Cli.c" -o "$B/o/Tex_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Layout.olean" -c "$B/c/Tex_Layout.c" "src/Tex/Layout.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Layout.c" -o "$B/o/Tex_Layout.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Config.olean" -c "$B/c/Tex_Config.c" "src/Tex/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Config.c" -o "$B/o/Tex_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Wrap.olean" -c "$B/c/Tex_Wrap.c" "src/Tex/Wrap.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Wrap.c" -o "$B/o/Tex_Wrap.o"
"$TC/bin/lean" -R src -o "$B/lean/Tex/Main.olean" -c "$B/c/Tex_Main.c" "src/Tex/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Tex_Main.c" -o "$B/o/Tex_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Tex_Types.o" \
  "$B/o/Tex_Runtime.o" \
  "$B/o/Tex_Settings.o" \
  "$B/o/Tex_LayoutLex.o" \
  "$B/o/Tex_Docs.o" \
  "$B/o/Tex_Service.o" \
  "$B/o/Tex_Dispatch.o" \
  "$B/o/Tex_Paths.o" \
  "$B/o/Tex_Cli.o" \
  "$B/o/Tex_Layout.o" \
  "$B/o/Tex_Config.o" \
  "$B/o/Tex_Wrap.o" \
  "$B/o/Tex_Main.o" \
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
