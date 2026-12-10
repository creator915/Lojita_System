#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Yj"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Printable.olean" -c "$B/c/Yj_Printable.c" "src/Yj/Printable.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Printable.c" -o "$B/o/Yj_Printable.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/BytesText.olean" -c "$B/c/Yj_BytesText.c" "src/Yj/BytesText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_BytesText.c" -o "$B/o/Yj_BytesText.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Types.olean" -c "$B/c/Yj_Types.c" "src/Yj/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Types.c" -o "$B/o/Yj_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Numeric.olean" -c "$B/c/Yj_Numeric.c" "src/Yj/Numeric.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Numeric.c" -o "$B/o/Yj_Numeric.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Dates.olean" -c "$B/c/Yj_Dates.c" "src/Yj/Dates.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Dates.c" -o "$B/o/Yj_Dates.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/YamlScalar.olean" -c "$B/c/Yj_YamlScalar.c" "src/Yj/YamlScalar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_YamlScalar.c" -o "$B/o/Yj_YamlScalar.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/YamlScan.olean" -c "$B/c/Yj_YamlScan.c" "src/Yj/YamlScan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_YamlScan.c" -o "$B/o/Yj_YamlScan.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Cli.olean" -c "$B/c/Yj_Cli.c" "src/Yj/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Cli.c" -o "$B/o/Yj_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Input.olean" -c "$B/c/Yj_Input.c" "src/Yj/Input.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Input.c" -o "$B/o/Yj_Input.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/YamlResolve.olean" -c "$B/c/Yj_YamlResolve.c" "src/Yj/YamlResolve.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_YamlResolve.c" -o "$B/o/Yj_YamlResolve.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/TomlText.olean" -c "$B/c/Yj_TomlText.c" "src/Yj/TomlText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_TomlText.c" -o "$B/o/Yj_TomlText.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/YamlFmtScalar.olean" -c "$B/c/Yj_YamlFmtScalar.c" "src/Yj/YamlFmtScalar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_YamlFmtScalar.c" -o "$B/o/Yj_YamlFmtScalar.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/TomlScalar.olean" -c "$B/c/Yj_TomlScalar.c" "src/Yj/TomlScalar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_TomlScalar.c" -o "$B/o/Yj_TomlScalar.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/TomlTable.olean" -c "$B/c/Yj_TomlTable.c" "src/Yj/TomlTable.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_TomlTable.c" -o "$B/o/Yj_TomlTable.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/TomlEmit.olean" -c "$B/c/Yj_TomlEmit.c" "src/Yj/TomlEmit.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_TomlEmit.c" -o "$B/o/Yj_TomlEmit.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Toml.olean" -c "$B/c/Yj_Toml.c" "src/Yj/Toml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Toml.c" -o "$B/o/Yj_Toml.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Json.olean" -c "$B/c/Yj_Json.c" "src/Yj/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Json.c" -o "$B/o/Yj_Json.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Convert.olean" -c "$B/c/Yj_Convert.c" "src/Yj/Convert.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Convert.c" -o "$B/o/Yj_Convert.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Runner.olean" -c "$B/c/Yj_Runner.c" "src/Yj/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Runner.c" -o "$B/o/Yj_Runner.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/YamlFlow.olean" -c "$B/c/Yj_YamlFlow.c" "src/Yj/YamlFlow.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_YamlFlow.c" -o "$B/o/Yj_YamlFlow.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/HclLex.olean" -c "$B/c/Yj_HclLex.c" "src/Yj/HclLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_HclLex.c" -o "$B/o/Yj_HclLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/HclTree.olean" -c "$B/c/Yj_HclTree.c" "src/Yj/HclTree.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_HclTree.c" -o "$B/o/Yj_HclTree.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Hcl.olean" -c "$B/c/Yj_Hcl.c" "src/Yj/Hcl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Hcl.c" -o "$B/o/Yj_Hcl.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Yaml.olean" -c "$B/c/Yj_Yaml.c" "src/Yj/Yaml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Yaml.c" -o "$B/o/Yj_Yaml.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/YamlOut.olean" -c "$B/c/Yj_YamlOut.c" "src/Yj/YamlOut.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_YamlOut.c" -o "$B/o/Yj_YamlOut.o"
"$TC/bin/lean" -R src -o "$B/lean/Yj/Main.olean" -c "$B/c/Yj_Main.c" "src/Yj/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Yj_Main.c" -o "$B/o/Yj_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Yj_Printable.o" \
  "$B/o/Yj_BytesText.o" \
  "$B/o/Yj_Types.o" \
  "$B/o/Yj_Numeric.o" \
  "$B/o/Yj_Dates.o" \
  "$B/o/Yj_YamlScalar.o" \
  "$B/o/Yj_YamlScan.o" \
  "$B/o/Yj_Cli.o" \
  "$B/o/Yj_Input.o" \
  "$B/o/Yj_YamlResolve.o" \
  "$B/o/Yj_TomlText.o" \
  "$B/o/Yj_YamlFmtScalar.o" \
  "$B/o/Yj_TomlScalar.o" \
  "$B/o/Yj_TomlTable.o" \
  "$B/o/Yj_TomlEmit.o" \
  "$B/o/Yj_Toml.o" \
  "$B/o/Yj_Json.o" \
  "$B/o/Yj_Convert.o" \
  "$B/o/Yj_Runner.o" \
  "$B/o/Yj_YamlFlow.o" \
  "$B/o/Yj_HclLex.o" \
  "$B/o/Yj_HclTree.o" \
  "$B/o/Yj_Hcl.o" \
  "$B/o/Yj_Yaml.o" \
  "$B/o/Yj_YamlOut.o" \
  "$B/o/Yj_Main.o" \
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
