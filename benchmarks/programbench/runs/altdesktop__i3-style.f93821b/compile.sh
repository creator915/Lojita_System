#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/I3Style"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/ThemeSyntax.olean" -c "$B/c/I3Style_ThemeSyntax.c" "src/I3Style/ThemeSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_ThemeSyntax.c" -o "$B/o/I3Style_ThemeSyntax.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/ThemeYaml.olean" -c "$B/c/I3Style_ThemeYaml.c" "src/I3Style/ThemeYaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_ThemeYaml.c" -o "$B/o/I3Style_ThemeYaml.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Types.olean" -c "$B/c/I3Style_Types.c" "src/I3Style/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Types.c" -o "$B/o/I3Style_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/ThemeCodec.olean" -c "$B/c/I3Style_ThemeCodec.c" "src/I3Style/ThemeCodec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_ThemeCodec.c" -o "$B/o/I3Style_ThemeCodec.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Cli.olean" -c "$B/c/I3Style_Cli.c" "src/I3Style/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Cli.c" -o "$B/o/I3Style_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Platform.olean" -c "$B/c/I3Style_Platform.c" "src/I3Style/Platform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Platform.c" -o "$B/o/I3Style_Platform.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Validator.olean" -c "$B/c/I3Style_Validator.c" "src/I3Style/Validator.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Validator.c" -o "$B/o/I3Style_Validator.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Effects.olean" -c "$B/c/I3Style_Effects.c" "src/I3Style/Effects.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Effects.c" -o "$B/o/I3Style_Effects.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Application.olean" -c "$B/c/I3Style_Application.c" "src/I3Style/Application.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Application.c" -o "$B/o/I3Style_Application.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/ConfigSyntax.olean" -c "$B/c/I3Style_ConfigSyntax.c" "src/I3Style/ConfigSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_ConfigSyntax.c" -o "$B/o/I3Style_ConfigSyntax.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Config.olean" -c "$B/c/I3Style_Config.c" "src/I3Style/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Config.c" -o "$B/o/I3Style_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/ThemePalettes.olean" -c "$B/c/I3Style_ThemePalettes.c" "src/I3Style/ThemePalettes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_ThemePalettes.c" -o "$B/o/I3Style_ThemePalettes.o"
"$TC/bin/lean" -R src -o "$B/lean/I3Style/Main.olean" -c "$B/c/I3Style_Main.c" "src/I3Style/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/I3Style_Main.c" -o "$B/o/I3Style_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/I3Style_ThemeSyntax.o" \
  "$B/o/I3Style_ThemeYaml.o" \
  "$B/o/I3Style_Types.o" \
  "$B/o/I3Style_ThemeCodec.o" \
  "$B/o/I3Style_Cli.o" \
  "$B/o/I3Style_Platform.o" \
  "$B/o/I3Style_Validator.o" \
  "$B/o/I3Style_Effects.o" \
  "$B/o/I3Style_Application.o" \
  "$B/o/I3Style_ConfigSyntax.o" \
  "$B/o/I3Style_Config.o" \
  "$B/o/I3Style_ThemePalettes.o" \
  "$B/o/I3Style_Main.o" \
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
