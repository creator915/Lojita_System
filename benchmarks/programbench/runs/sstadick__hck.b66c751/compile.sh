#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Hck"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Types.olean" -c "$B/c/Hck_Types.c" "src/Hck/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Types.c" -o "$B/o/Hck_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Unicode.olean" -c "$B/c/Hck_Unicode.c" "src/Hck/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Unicode.c" -o "$B/o/Hck_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/RegexAst.olean" -c "$B/c/Hck_RegexAst.c" "src/Hck/RegexAst.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_RegexAst.c" -o "$B/o/Hck_RegexAst.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/RegexReader.olean" -c "$B/c/Hck_RegexReader.c" "src/Hck/RegexReader.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_RegexReader.c" -o "$B/o/Hck_RegexReader.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/RegexParser.olean" -c "$B/c/Hck_RegexParser.c" "src/Hck/RegexParser.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_RegexParser.c" -o "$B/o/Hck_RegexParser.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Select.olean" -c "$B/c/Hck_Select.c" "src/Hck/Select.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Select.c" -o "$B/o/Hck_Select.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/RegexCode.olean" -c "$B/c/Hck_RegexCode.c" "src/Hck/RegexCode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_RegexCode.c" -o "$B/o/Hck_RegexCode.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Runtime.olean" -c "$B/c/Hck_Runtime.c" "src/Hck/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Runtime.c" -o "$B/o/Hck_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Inflate.olean" -c "$B/c/Hck_Inflate.c" "src/Hck/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Inflate.c" -o "$B/o/Hck_Inflate.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Codec.olean" -c "$B/c/Hck_Codec.c" "src/Hck/Codec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Codec.c" -o "$B/o/Hck_Codec.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Bgzf.olean" -c "$B/c/Hck_Bgzf.c" "src/Hck/Bgzf.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Bgzf.c" -o "$B/o/Hck_Bgzf.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Blocks.olean" -c "$B/c/Hck_Blocks.c" "src/Hck/Blocks.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Blocks.c" -o "$B/o/Hck_Blocks.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Cli.olean" -c "$B/c/Hck_Cli.c" "src/Hck/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Cli.c" -o "$B/o/Hck_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Layout.olean" -c "$B/c/Hck_Layout.c" "src/Hck/Layout.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Layout.c" -o "$B/o/Hck_Layout.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Cut.olean" -c "$B/c/Hck_Cut.c" "src/Hck/Cut.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Cut.c" -o "$B/o/Hck_Cut.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Streams.olean" -c "$B/c/Hck_Streams.c" "src/Hck/Streams.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Streams.c" -o "$B/o/Hck_Streams.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Regex.olean" -c "$B/c/Hck_Regex.c" "src/Hck/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Regex.c" -o "$B/o/Hck_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Hck/Main.olean" -c "$B/c/Hck_Main.c" "src/Hck/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Hck_Main.c" -o "$B/o/Hck_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Hck_Types.o" \
  "$B/o/Hck_Unicode.o" \
  "$B/o/Hck_RegexAst.o" \
  "$B/o/Hck_RegexReader.o" \
  "$B/o/Hck_RegexParser.o" \
  "$B/o/Hck_Select.o" \
  "$B/o/Hck_RegexCode.o" \
  "$B/o/Hck_Runtime.o" \
  "$B/o/Hck_Inflate.o" \
  "$B/o/Hck_Codec.o" \
  "$B/o/Hck_Bgzf.o" \
  "$B/o/Hck_Blocks.o" \
  "$B/o/Hck_Cli.o" \
  "$B/o/Hck_Layout.o" \
  "$B/o/Hck_Cut.o" \
  "$B/o/Hck_Streams.o" \
  "$B/o/Hck_Regex.o" \
  "$B/o/Hck_Main.o" \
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
