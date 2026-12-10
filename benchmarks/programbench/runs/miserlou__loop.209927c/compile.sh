#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Repeat"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Types.olean" -c "$B/c/Repeat_Types.c" "src/Repeat/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Types.c" -o "$B/o/Repeat_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Host.olean" -c "$B/c/Repeat_Host.c" "src/Repeat/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Host.c" -o "$B/o/Repeat_Host.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Command.olean" -c "$B/c/Repeat_Command.c" "src/Repeat/Command.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Command.c" -o "$B/o/Repeat_Command.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Stage.olean" -c "$B/c/Repeat_Stage.c" "src/Repeat/Stage.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Stage.c" -o "$B/o/Repeat_Stage.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/ShellFlags.olean" -c "$B/c/Repeat_ShellFlags.c" "src/Repeat/ShellFlags.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_ShellFlags.c" -o "$B/o/Repeat_ShellFlags.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/ScriptFile.olean" -c "$B/c/Repeat_ScriptFile.c" "src/Repeat/ScriptFile.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_ScriptFile.c" -o "$B/o/Repeat_ScriptFile.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Predicate.olean" -c "$B/c/Repeat_Predicate.c" "src/Repeat/Predicate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Predicate.c" -o "$B/o/Repeat_Predicate.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Substitution.olean" -c "$B/c/Repeat_Substitution.c" "src/Repeat/Substitution.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Substitution.c" -o "$B/o/Repeat_Substitution.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Engine.olean" -c "$B/c/Repeat_Engine.c" "src/Repeat/Engine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Engine.c" -o "$B/o/Repeat_Engine.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Driver.olean" -c "$B/c/Repeat_Driver.c" "src/Repeat/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Driver.c" -o "$B/o/Repeat_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Values.olean" -c "$B/c/Repeat_Values.c" "src/Repeat/Values.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Values.c" -o "$B/o/Repeat_Values.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Raw.olean" -c "$B/c/Repeat_Raw.c" "src/Repeat/Raw.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Raw.c" -o "$B/o/Repeat_Raw.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Arith.olean" -c "$B/c/Repeat_Arith.c" "src/Repeat/Arith.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Arith.c" -o "$B/o/Repeat_Arith.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Expansion.olean" -c "$B/c/Repeat_Expansion.c" "src/Repeat/Expansion.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Expansion.c" -o "$B/o/Repeat_Expansion.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Syntax.olean" -c "$B/c/Repeat_Syntax.c" "src/Repeat/Syntax.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Syntax.c" -o "$B/o/Repeat_Syntax.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/HereDoc.olean" -c "$B/c/Repeat_HereDoc.c" "src/Repeat/HereDoc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_HereDoc.c" -o "$B/o/Repeat_HereDoc.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/PatternUnicode.olean" -c "$B/c/Repeat_PatternUnicode.c" "src/Repeat/PatternUnicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_PatternUnicode.c" -o "$B/o/Repeat_PatternUnicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/PatternCore.olean" -c "$B/c/Repeat_PatternCore.c" "src/Repeat/PatternCore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_PatternCore.c" -o "$B/o/Repeat_PatternCore.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/PatternClass.olean" -c "$B/c/Repeat_PatternClass.c" "src/Repeat/PatternClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_PatternClass.c" -o "$B/o/Repeat_PatternClass.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Process.olean" -c "$B/c/Repeat_Process.c" "src/Repeat/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Process.c" -o "$B/o/Repeat_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Cli.olean" -c "$B/c/Repeat_Cli.c" "src/Repeat/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Cli.c" -o "$B/o/Repeat_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Pattern.olean" -c "$B/c/Repeat_Pattern.c" "src/Repeat/Pattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Pattern.c" -o "$B/o/Repeat_Pattern.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Builtins.olean" -c "$B/c/Repeat_Builtins.c" "src/Repeat/Builtins.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Builtins.c" -o "$B/o/Repeat_Builtins.o"
"$TC/bin/lean" -R src -o "$B/lean/Repeat/Main.olean" -c "$B/c/Repeat_Main.c" "src/Repeat/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Repeat_Main.c" -o "$B/o/Repeat_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Repeat_Types.o" \
  "$B/o/Repeat_Host.o" \
  "$B/o/Repeat_Command.o" \
  "$B/o/Repeat_Stage.o" \
  "$B/o/Repeat_ShellFlags.o" \
  "$B/o/Repeat_ScriptFile.o" \
  "$B/o/Repeat_Predicate.o" \
  "$B/o/Repeat_Substitution.o" \
  "$B/o/Repeat_Engine.o" \
  "$B/o/Repeat_Driver.o" \
  "$B/o/Repeat_Values.o" \
  "$B/o/Repeat_Raw.o" \
  "$B/o/Repeat_Arith.o" \
  "$B/o/Repeat_Expansion.o" \
  "$B/o/Repeat_Syntax.o" \
  "$B/o/Repeat_HereDoc.o" \
  "$B/o/Repeat_PatternUnicode.o" \
  "$B/o/Repeat_PatternCore.o" \
  "$B/o/Repeat_PatternClass.o" \
  "$B/o/Repeat_Process.o" \
  "$B/o/Repeat_Cli.o" \
  "$B/o/Repeat_Pattern.o" \
  "$B/o/Repeat_Builtins.o" \
  "$B/o/Repeat_Main.o" \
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
