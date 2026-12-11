#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Rnr"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Types.olean" -c "$B/c/Rnr_Types.c" "src/Rnr/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Types.c" -o "$B/o/Rnr_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Util.olean" -c "$B/c/Rnr_Util.c" "src/Rnr/Util.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Util.c" -o "$B/o/Rnr_Util.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Plan.olean" -c "$B/c/Rnr_Plan.c" "src/Rnr/Plan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Plan.c" -o "$B/o/Rnr_Plan.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Ops.olean" -c "$B/c/Rnr_Ops.c" "src/Rnr/Ops.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Ops.c" -o "$B/o/Rnr_Ops.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Walk.olean" -c "$B/c/Rnr_Walk.c" "src/Rnr/Walk.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Walk.c" -o "$B/o/Rnr_Walk.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Display.olean" -c "$B/c/Rnr_Display.c" "src/Rnr/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Display.c" -o "$B/o/Rnr_Display.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Dump.olean" -c "$B/c/Rnr_Dump.c" "src/Rnr/Dump.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Dump.c" -o "$B/o/Rnr_Dump.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/CliStyle.olean" -c "$B/c/Rnr_CliStyle.c" "src/Rnr/CliStyle.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_CliStyle.c" -o "$B/o/Rnr_CliStyle.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Driver.olean" -c "$B/c/Rnr_Driver.c" "src/Rnr/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Driver.c" -o "$B/o/Rnr_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxExtra.olean" -c "$B/c/Rnr_RxExtra.c" "src/Rnr/RxExtra.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxExtra.c" -o "$B/o/Rnr_RxExtra.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxUnicode.olean" -c "$B/c/Rnr_RxUnicode.c" "src/Rnr/RxUnicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxUnicode.c" -o "$B/o/Rnr_RxUnicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxCase.olean" -c "$B/c/Rnr_RxCase.c" "src/Rnr/RxCase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxCase.c" -o "$B/o/Rnr_RxCase.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxBase.olean" -c "$B/c/Rnr_RxBase.c" "src/Rnr/RxBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxBase.c" -o "$B/o/Rnr_RxBase.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxResolve.olean" -c "$B/c/Rnr_RxResolve.c" "src/Rnr/RxResolve.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxResolve.c" -o "$B/o/Rnr_RxResolve.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxEscape.olean" -c "$B/c/Rnr_RxEscape.c" "src/Rnr/RxEscape.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxEscape.c" -o "$B/o/Rnr_RxEscape.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxClass.olean" -c "$B/c/Rnr_RxClass.c" "src/Rnr/RxClass.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxClass.c" -o "$B/o/Rnr_RxClass.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Ascii.olean" -c "$B/c/Rnr_Ascii.c" "src/Rnr/Ascii.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Ascii.c" -o "$B/o/Rnr_Ascii.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxParse.olean" -c "$B/c/Rnr_RxParse.c" "src/Rnr/RxParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxParse.c" -o "$B/o/Rnr_RxParse.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Cli.olean" -c "$B/c/Rnr_Cli.c" "src/Rnr/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Cli.c" -o "$B/o/Rnr_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/RxMachine.olean" -c "$B/c/Rnr_RxMachine.c" "src/Rnr/RxMachine.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_RxMachine.c" -o "$B/o/Rnr_RxMachine.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Regex.olean" -c "$B/c/Rnr_Regex.c" "src/Rnr/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Regex.c" -o "$B/o/Rnr_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Rnr/Main.olean" -c "$B/c/Rnr_Main.c" "src/Rnr/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Rnr_Main.c" -o "$B/o/Rnr_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Rnr_Types.o" \
  "$B/o/Rnr_Util.o" \
  "$B/o/Rnr_Plan.o" \
  "$B/o/Rnr_Ops.o" \
  "$B/o/Rnr_Walk.o" \
  "$B/o/Rnr_Display.o" \
  "$B/o/Rnr_Dump.o" \
  "$B/o/Rnr_CliStyle.o" \
  "$B/o/Rnr_Driver.o" \
  "$B/o/Rnr_RxExtra.o" \
  "$B/o/Rnr_RxUnicode.o" \
  "$B/o/Rnr_RxCase.o" \
  "$B/o/Rnr_RxBase.o" \
  "$B/o/Rnr_RxResolve.o" \
  "$B/o/Rnr_RxEscape.o" \
  "$B/o/Rnr_RxClass.o" \
  "$B/o/Rnr_Ascii.o" \
  "$B/o/Rnr_RxParse.o" \
  "$B/o/Rnr_Cli.o" \
  "$B/o/Rnr_RxMachine.o" \
  "$B/o/Rnr_Regex.o" \
  "$B/o/Rnr_Main.o" \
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
