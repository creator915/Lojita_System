#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Xsv"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Types.olean" -c "$B/c/Xsv_Types.c" "src/Xsv/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Types.c" -o "$B/o/Xsv_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/StatsFreq.olean" -c "$B/c/Xsv_StatsFreq.c" "src/Xsv/StatsFreq.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_StatsFreq.c" -o "$B/o/Xsv_StatsFreq.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/StatsFloat.olean" -c "$B/c/Xsv_StatsFloat.c" "src/Xsv/StatsFloat.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_StatsFloat.c" -o "$B/o/Xsv_StatsFloat.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Unicode.olean" -c "$B/c/Xsv_Unicode.c" "src/Xsv/Unicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Unicode.c" -o "$B/o/Xsv_Unicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/RegexCase.olean" -c "$B/c/Xsv_RegexCase.c" "src/Xsv/RegexCase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_RegexCase.c" -o "$B/o/Xsv_RegexCase.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Text.olean" -c "$B/c/Xsv_Text.c" "src/Xsv/Text.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Text.c" -o "$B/o/Xsv_Text.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/RegexChars.olean" -c "$B/c/Xsv_RegexChars.c" "src/Xsv/RegexChars.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_RegexChars.c" -o "$B/o/Xsv_RegexChars.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/RowRandom.olean" -c "$B/c/Xsv_RowRandom.c" "src/Xsv/RowRandom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_RowRandom.c" -o "$B/o/Xsv_RowRandom.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/RegexVM.olean" -c "$B/c/Xsv_RegexVM.c" "src/Xsv/RegexVM.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_RegexVM.c" -o "$B/o/Xsv_RegexVM.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/RegexAtom.olean" -c "$B/c/Xsv_RegexAtom.c" "src/Xsv/RegexAtom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_RegexAtom.c" -o "$B/o/Xsv_RegexAtom.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Regex.olean" -c "$B/c/Xsv_Regex.c" "src/Xsv/Regex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Regex.c" -o "$B/o/Xsv_Regex.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Selector.olean" -c "$B/c/Xsv_Selector.c" "src/Xsv/Selector.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Selector.c" -o "$B/o/Xsv_Selector.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Csv.olean" -c "$B/c/Xsv_Csv.c" "src/Xsv/Csv.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Csv.c" -o "$B/o/Xsv_Csv.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/View.olean" -c "$B/c/Xsv_View.c" "src/Xsv/View.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_View.c" -o "$B/o/Xsv_View.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Transform.olean" -c "$B/c/Xsv_Transform.c" "src/Xsv/Transform.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Transform.c" -o "$B/o/Xsv_Transform.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Sampler.olean" -c "$B/c/Xsv_Sampler.c" "src/Xsv/Sampler.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Sampler.c" -o "$B/o/Xsv_Sampler.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/StatsColumn.olean" -c "$B/c/Xsv_StatsColumn.c" "src/Xsv/StatsColumn.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_StatsColumn.c" -o "$B/o/Xsv_StatsColumn.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Stats.olean" -c "$B/c/Xsv_Stats.c" "src/Xsv/Stats.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Stats.c" -o "$B/o/Xsv_Stats.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Files.olean" -c "$B/c/Xsv_Files.c" "src/Xsv/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Files.c" -o "$B/o/Xsv_Files.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Runtime.olean" -c "$B/c/Xsv_Runtime.c" "src/Xsv/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Runtime.c" -o "$B/o/Xsv_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/RowNumeric.olean" -c "$B/c/Xsv_RowNumeric.c" "src/Xsv/RowNumeric.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_RowNumeric.c" -o "$B/o/Xsv_RowNumeric.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/MultiUnicode.olean" -c "$B/c/Xsv_MultiUnicode.c" "src/Xsv/MultiUnicode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_MultiUnicode.c" -o "$B/o/Xsv_MultiUnicode.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Cli.olean" -c "$B/c/Xsv_Cli.c" "src/Xsv/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Cli.c" -o "$B/o/Xsv_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Rows.olean" -c "$B/c/Xsv_Rows.c" "src/Xsv/Rows.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Rows.c" -o "$B/o/Xsv_Rows.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Help.olean" -c "$B/c/Xsv_Help.c" "src/Xsv/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Help.c" -o "$B/o/Xsv_Help.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Multi.olean" -c "$B/c/Xsv_Multi.c" "src/Xsv/Multi.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Multi.c" -o "$B/o/Xsv_Multi.o"
"$TC/bin/lean" -R src -o "$B/lean/Xsv/Main.olean" -c "$B/c/Xsv_Main.c" "src/Xsv/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xsv_Main.c" -o "$B/o/Xsv_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Xsv_Types.o" \
  "$B/o/Xsv_StatsFreq.o" \
  "$B/o/Xsv_StatsFloat.o" \
  "$B/o/Xsv_Unicode.o" \
  "$B/o/Xsv_RegexCase.o" \
  "$B/o/Xsv_Text.o" \
  "$B/o/Xsv_RegexChars.o" \
  "$B/o/Xsv_RowRandom.o" \
  "$B/o/Xsv_RegexVM.o" \
  "$B/o/Xsv_RegexAtom.o" \
  "$B/o/Xsv_Regex.o" \
  "$B/o/Xsv_Selector.o" \
  "$B/o/Xsv_Csv.o" \
  "$B/o/Xsv_View.o" \
  "$B/o/Xsv_Transform.o" \
  "$B/o/Xsv_Sampler.o" \
  "$B/o/Xsv_StatsColumn.o" \
  "$B/o/Xsv_Stats.o" \
  "$B/o/Xsv_Files.o" \
  "$B/o/Xsv_Runtime.o" \
  "$B/o/Xsv_RowNumeric.o" \
  "$B/o/Xsv_MultiUnicode.o" \
  "$B/o/Xsv_Cli.o" \
  "$B/o/Xsv_Rows.o" \
  "$B/o/Xsv_Help.o" \
  "$B/o/Xsv_Multi.o" \
  "$B/o/Xsv_Main.o" \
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
