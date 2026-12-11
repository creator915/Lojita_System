#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Pls"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Pls/CfgYaml.olean" -c "$B/c/Pls_CfgYaml.c" "src/Pls/CfgYaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_CfgYaml.c" -o "$B/o/Pls_CfgYaml.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Types.olean" -c "$B/c/Pls_Types.c" "src/Pls/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Types.c" -o "$B/o/Pls_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Config.olean" -c "$B/c/Pls_Config.c" "src/Pls/Config.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Config.c" -o "$B/o/Pls_Config.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/ConfigIO.olean" -c "$B/c/Pls_ConfigIO.c" "src/Pls/ConfigIO.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_ConfigIO.c" -o "$B/o/Pls_ConfigIO.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Vcs.olean" -c "$B/c/Pls_Vcs.c" "src/Pls/Vcs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Vcs.c" -o "$B/o/Pls_Vcs.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Runtime.olean" -c "$B/c/Pls_Runtime.c" "src/Pls/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Runtime.c" -o "$B/o/Pls_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Dispatch.olean" -c "$B/c/Pls_Dispatch.c" "src/Pls/Dispatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Dispatch.c" -o "$B/o/Pls_Dispatch.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Grid.olean" -c "$B/c/Pls_Grid.c" "src/Pls/Grid.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Grid.c" -o "$B/o/Pls_Grid.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Look.olean" -c "$B/c/Pls_Look.c" "src/Pls/Look.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Look.c" -o "$B/o/Pls_Look.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Cli.olean" -c "$B/c/Pls_Cli.c" "src/Pls/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Cli.c" -o "$B/o/Pls_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Ui.olean" -c "$B/c/Pls_Ui.c" "src/Pls/Ui.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Ui.c" -o "$B/o/Pls_Ui.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Filter.olean" -c "$B/c/Pls_Filter.c" "src/Pls/Filter.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Filter.c" -o "$B/o/Pls_Filter.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Detail.olean" -c "$B/c/Pls_Detail.c" "src/Pls/Detail.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Detail.c" -o "$B/o/Pls_Detail.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Birth.olean" -c "$B/c/Pls_Birth.c" "src/Pls/Birth.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Birth.c" -o "$B/o/Pls_Birth.o"
"$TC/bin/lean" -R src -o "$B/lean/Pls/Main.olean" -c "$B/c/Pls_Main.c" "src/Pls/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Pls_Main.c" -o "$B/o/Pls_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Pls_CfgYaml.o" \
  "$B/o/Pls_Types.o" \
  "$B/o/Pls_Config.o" \
  "$B/o/Pls_ConfigIO.o" \
  "$B/o/Pls_Vcs.o" \
  "$B/o/Pls_Runtime.o" \
  "$B/o/Pls_Dispatch.o" \
  "$B/o/Pls_Grid.o" \
  "$B/o/Pls_Look.o" \
  "$B/o/Pls_Cli.o" \
  "$B/o/Pls_Ui.o" \
  "$B/o/Pls_Filter.o" \
  "$B/o/Pls_Detail.o" \
  "$B/o/Pls_Birth.o" \
  "$B/o/Pls_Main.o" \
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
