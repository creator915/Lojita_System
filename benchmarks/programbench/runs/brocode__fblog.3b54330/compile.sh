#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Fblog"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaNum.olean" -c "$B/c/Fblog_LuaNum.c" "src/Fblog/LuaNum.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaNum.c" -o "$B/o/Fblog_LuaNum.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaPat.olean" -c "$B/c/Fblog_LuaPat.c" "src/Fblog/LuaPat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaPat.c" -o "$B/o/Fblog_LuaPat.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaLex.olean" -c "$B/c/Fblog_LuaLex.c" "src/Fblog/LuaLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaLex.c" -o "$B/o/Fblog_LuaLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaSyntax.olean" -c "$B/c/Fblog_LuaSyntax.c" "src/Fblog/LuaSyntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaSyntax.c" -o "$B/o/Fblog_LuaSyntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Types.olean" -c "$B/c/Fblog_Types.c" "src/Fblog/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Types.c" -o "$B/o/Fblog_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaVM.olean" -c "$B/c/Fblog_LuaVM.c" "src/Fblog/LuaVM.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaVM.c" -o "$B/o/Fblog_LuaVM.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaString.olean" -c "$B/c/Fblog_LuaString.c" "src/Fblog/LuaString.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaString.c" -o "$B/o/Fblog_LuaString.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaLib.olean" -c "$B/c/Fblog_LuaLib.c" "src/Fblog/LuaLib.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaLib.c" -o "$B/o/Fblog_LuaLib.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Completion.olean" -c "$B/c/Fblog_Completion.c" "src/Fblog/Completion.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Completion.c" -o "$B/o/Fblog_Completion.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Cli.olean" -c "$B/c/Fblog_Cli.c" "src/Fblog/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Cli.c" -o "$B/o/Fblog_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Config.olean" -c "$B/c/Fblog_Config.c" "src/Fblog/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Config.c" -o "$B/o/Fblog_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/ConfigError.olean" -c "$B/c/Fblog_ConfigError.c" "src/Fblog/ConfigError.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_ConfigError.c" -o "$B/o/Fblog_ConfigError.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Json.olean" -c "$B/c/Fblog_Json.c" "src/Fblog/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Json.c" -o "$B/o/Fblog_Json.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Normalize.olean" -c "$B/c/Fblog_Normalize.c" "src/Fblog/Normalize.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Normalize.c" -o "$B/o/Fblog_Normalize.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Render.olean" -c "$B/c/Fblog_Render.c" "src/Fblog/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Render.c" -o "$B/o/Fblog_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Line.olean" -c "$B/c/Fblog_Line.c" "src/Fblog/Line.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Line.c" -o "$B/o/Fblog_Line.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Validate.olean" -c "$B/c/Fblog_Validate.c" "src/Fblog/Validate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Validate.c" -o "$B/o/Fblog_Validate.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Runtime.olean" -c "$B/c/Fblog_Runtime.c" "src/Fblog/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Runtime.c" -o "$B/o/Fblog_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/App.olean" -c "$B/c/Fblog_App.c" "src/Fblog/App.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_App.c" -o "$B/o/Fblog_App.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/LuaEval.olean" -c "$B/c/Fblog_LuaEval.c" "src/Fblog/LuaEval.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_LuaEval.c" -o "$B/o/Fblog_LuaEval.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Filter.olean" -c "$B/c/Fblog_Filter.c" "src/Fblog/Filter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Filter.c" -o "$B/o/Fblog_Filter.o"
"$TC/bin/lean" -R src -o "$B/lean/Fblog/Main.olean" -c "$B/c/Fblog_Main.c" "src/Fblog/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Fblog_Main.c" -o "$B/o/Fblog_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Fblog_LuaNum.o" \
  "$B/o/Fblog_LuaPat.o" \
  "$B/o/Fblog_LuaLex.o" \
  "$B/o/Fblog_LuaSyntax.o" \
  "$B/o/Fblog_Types.o" \
  "$B/o/Fblog_LuaVM.o" \
  "$B/o/Fblog_LuaString.o" \
  "$B/o/Fblog_LuaLib.o" \
  "$B/o/Fblog_Completion.o" \
  "$B/o/Fblog_Cli.o" \
  "$B/o/Fblog_Config.o" \
  "$B/o/Fblog_ConfigError.o" \
  "$B/o/Fblog_Json.o" \
  "$B/o/Fblog_Normalize.o" \
  "$B/o/Fblog_Render.o" \
  "$B/o/Fblog_Line.o" \
  "$B/o/Fblog_Validate.o" \
  "$B/o/Fblog_Runtime.o" \
  "$B/o/Fblog_App.o" \
  "$B/o/Fblog_LuaEval.o" \
  "$B/o/Fblog_Filter.o" \
  "$B/o/Fblog_Main.o" \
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
