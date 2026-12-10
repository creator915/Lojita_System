#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Surgeon"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Types.olean" -c "$B/c/Surgeon_Types.c" "src/Surgeon/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Types.c" -o "$B/o/Surgeon_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Engine.olean" -c "$B/c/Surgeon_Engine.c" "src/Surgeon/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Engine.c" -o "$B/o/Surgeon_Engine.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Runtime.olean" -c "$B/c/Surgeon_Runtime.c" "src/Surgeon/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Runtime.c" -o "$B/o/Surgeon_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Driver.olean" -c "$B/c/Surgeon_Driver.c" "src/Surgeon/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Driver.c" -o "$B/o/Surgeon_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/RegexTables.olean" -c "$B/c/Surgeon_RegexTables.c" "src/Surgeon/RegexTables.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_RegexTables.c" -o "$B/o/Surgeon_RegexTables.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/RegexChar.olean" -c "$B/c/Surgeon_RegexChar.c" "src/Surgeon/RegexChar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_RegexChar.c" -o "$B/o/Surgeon_RegexChar.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Tokens.olean" -c "$B/c/Surgeon_Tokens.c" "src/Surgeon/Tokens.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Tokens.c" -o "$B/o/Surgeon_Tokens.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/RegexSyntax.olean" -c "$B/c/Surgeon_RegexSyntax.c" "src/Surgeon/RegexSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_RegexSyntax.c" -o "$B/o/Surgeon_RegexSyntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/RegexCode.olean" -c "$B/c/Surgeon_RegexCode.c" "src/Surgeon/RegexCode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_RegexCode.c" -o "$B/o/Surgeon_RegexCode.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/PluginHttp.olean" -c "$B/c/Surgeon_PluginHttp.c" "src/Surgeon/PluginHttp.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_PluginHttp.c" -o "$B/o/Surgeon_PluginHttp.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/RegexBracket.olean" -c "$B/c/Surgeon_RegexBracket.c" "src/Surgeon/RegexBracket.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_RegexBracket.c" -o "$B/o/Surgeon_RegexBracket.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/RegexParse.olean" -c "$B/c/Surgeon_RegexParse.c" "src/Surgeon/RegexParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_RegexParse.c" -o "$B/o/Surgeon_RegexParse.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Network.olean" -c "$B/c/Surgeon_Network.c" "src/Surgeon/Network.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Network.c" -o "$B/o/Surgeon_Network.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Files.olean" -c "$B/c/Surgeon_Files.c" "src/Surgeon/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Files.c" -o "$B/o/Surgeon_Files.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Cli.olean" -c "$B/c/Surgeon_Cli.c" "src/Surgeon/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Cli.c" -o "$B/o/Surgeon_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/PluginJson.olean" -c "$B/c/Surgeon_PluginJson.c" "src/Surgeon/PluginJson.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_PluginJson.c" -o "$B/o/Surgeon_PluginJson.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/PluginRegistry.olean" -c "$B/c/Surgeon_PluginRegistry.c" "src/Surgeon/PluginRegistry.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_PluginRegistry.c" -o "$B/o/Surgeon_PluginRegistry.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/RegexVM.olean" -c "$B/c/Surgeon_RegexVM.c" "src/Surgeon/RegexVM.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_RegexVM.c" -o "$B/o/Surgeon_RegexVM.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Plugins.olean" -c "$B/c/Surgeon_Plugins.c" "src/Surgeon/Plugins.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Plugins.c" -o "$B/o/Surgeon_Plugins.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Regex.olean" -c "$B/c/Surgeon_Regex.c" "src/Surgeon/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Regex.c" -o "$B/o/Surgeon_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Extract.olean" -c "$B/c/Surgeon_Extract.c" "src/Surgeon/Extract.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Extract.c" -o "$B/o/Surgeon_Extract.o"
"$TC/bin/lean" -R src -o "$B/lean/Surgeon/Main.olean" -c "$B/c/Surgeon_Main.c" "src/Surgeon/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Surgeon_Main.c" -o "$B/o/Surgeon_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Surgeon_Types.o" \
  "$B/o/Surgeon_Engine.o" \
  "$B/o/Surgeon_Runtime.o" \
  "$B/o/Surgeon_Driver.o" \
  "$B/o/Surgeon_RegexTables.o" \
  "$B/o/Surgeon_RegexChar.o" \
  "$B/o/Surgeon_Tokens.o" \
  "$B/o/Surgeon_RegexSyntax.o" \
  "$B/o/Surgeon_RegexCode.o" \
  "$B/o/Surgeon_PluginHttp.o" \
  "$B/o/Surgeon_RegexBracket.o" \
  "$B/o/Surgeon_RegexParse.o" \
  "$B/o/Surgeon_Network.o" \
  "$B/o/Surgeon_Files.o" \
  "$B/o/Surgeon_Cli.o" \
  "$B/o/Surgeon_PluginJson.o" \
  "$B/o/Surgeon_PluginRegistry.o" \
  "$B/o/Surgeon_RegexVM.o" \
  "$B/o/Surgeon_Plugins.o" \
  "$B/o/Surgeon_Regex.o" \
  "$B/o/Surgeon_Extract.o" \
  "$B/o/Surgeon_Main.o" \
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
