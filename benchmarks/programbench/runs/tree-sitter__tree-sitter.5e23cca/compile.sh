#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ts"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Types.olean" -c "$B/c/Ts_Types.c" "src/Ts/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Types.c" -o "$B/o/Ts_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Format.olean" -c "$B/c/Ts_Format.c" "src/Ts/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Format.c" -o "$B/o/Ts_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Build.olean" -c "$B/c/Ts_Build.c" "src/Ts/Build.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Build.c" -o "$B/o/Ts_Build.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Host.olean" -c "$B/c/Ts_Host.c" "src/Ts/Host.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Host.c" -o "$B/o/Ts_Host.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Compiler.olean" -c "$B/c/Ts_Compiler.c" "src/Ts/Compiler.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Compiler.c" -o "$B/o/Ts_Compiler.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Emit.olean" -c "$B/c/Ts_Emit.c" "src/Ts/Emit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Emit.c" -o "$B/o/Ts_Emit.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/InitRepo.olean" -c "$B/c/Ts_InitRepo.c" "src/Ts/InitRepo.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_InitRepo.c" -o "$B/o/Ts_InitRepo.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Wizard.olean" -c "$B/c/Ts_Wizard.c" "src/Ts/Wizard.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Wizard.c" -o "$B/o/Ts_Wizard.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Files.olean" -c "$B/c/Ts_Files.c" "src/Ts/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Files.c" -o "$B/o/Ts_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Config.olean" -c "$B/c/Ts_Config.c" "src/Ts/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Config.c" -o "$B/o/Ts_Config.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Runtime.olean" -c "$B/c/Ts_Runtime.c" "src/Ts/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Runtime.c" -o "$B/o/Ts_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Native.olean" -c "$B/c/Ts_Native.c" "src/Ts/Native.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Native.c" -o "$B/o/Ts_Native.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Ver.olean" -c "$B/c/Ts_Ver.c" "src/Ts/Ver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Ver.c" -o "$B/o/Ts_Ver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/LR.olean" -c "$B/c/Ts_LR.c" "src/Ts/LR.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_LR.c" -o "$B/o/Ts_LR.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Gen.olean" -c "$B/c/Ts_Gen.c" "src/Ts/Gen.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Gen.c" -o "$B/o/Ts_Gen.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Commands.olean" -c "$B/c/Ts_Commands.c" "src/Ts/Commands.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Commands.c" -o "$B/o/Ts_Commands.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Cli.olean" -c "$B/c/Ts_Cli.c" "src/Ts/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Cli.c" -o "$B/o/Ts_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Palette.olean" -c "$B/c/Ts_Palette.c" "src/Ts/Palette.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Palette.c" -o "$B/o/Ts_Palette.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Completion.olean" -c "$B/c/Ts_Completion.c" "src/Ts/Completion.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Completion.c" -o "$B/o/Ts_Completion.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ts/Main.olean" -c "$B/c/Ts_Main.c" "src/Ts/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ts_Main.c" -o "$B/o/Ts_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ts_Types.o" \
  "$B/o/Ts_Format.o" \
  "$B/o/Ts_Build.o" \
  "$B/o/Ts_Host.o" \
  "$B/o/Ts_Compiler.o" \
  "$B/o/Ts_Emit.o" \
  "$B/o/Ts_InitRepo.o" \
  "$B/o/Ts_Wizard.o" \
  "$B/o/Ts_Files.o" \
  "$B/o/Ts_Config.o" \
  "$B/o/Ts_Runtime.o" \
  "$B/o/Ts_Native.o" \
  "$B/o/Ts_Ver.o" \
  "$B/o/Ts_LR.o" \
  "$B/o/Ts_Gen.o" \
  "$B/o/Ts_Commands.o" \
  "$B/o/Ts_Cli.o" \
  "$B/o/Ts_Palette.o" \
  "$B/o/Ts_Completion.o" \
  "$B/o/Ts_Main.o" \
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
