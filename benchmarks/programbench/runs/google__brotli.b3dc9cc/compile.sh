#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Br"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Br/DictData.olean" -c "$B/c/Br_DictData.c" "src/Br/DictData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_DictData.c" -o "$B/o/Br_DictData.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Words.olean" -c "$B/c/Br_Words.c" "src/Br/Words.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Words.c" -o "$B/o/Br_Words.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Types.olean" -c "$B/c/Br_Types.c" "src/Br/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Types.c" -o "$B/o/Br_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeBits.olean" -c "$B/c/Br_EncodeBits.c" "src/Br/EncodeBits.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeBits.c" -o "$B/o/Br_EncodeBits.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeCommand.olean" -c "$B/c/Br_EncodeCommand.c" "src/Br/EncodeCommand.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeCommand.c" -o "$B/o/Br_EncodeCommand.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeHuffman.olean" -c "$B/c/Br_EncodeHuffman.c" "src/Br/EncodeHuffman.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeHuffman.c" -o "$B/o/Br_EncodeHuffman.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeMath.olean" -c "$B/c/Br_EncodeMath.c" "src/Br/EncodeMath.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeMath.c" -o "$B/o/Br_EncodeMath.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeContext.olean" -c "$B/c/Br_EncodeContext.c" "src/Br/EncodeContext.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeContext.c" -o "$B/o/Br_EncodeContext.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeBlock.olean" -c "$B/c/Br_EncodeBlock.c" "src/Br/EncodeBlock.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeBlock.c" -o "$B/o/Br_EncodeBlock.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeLZ.olean" -c "$B/c/Br_EncodeLZ.c" "src/Br/EncodeLZ.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeLZ.c" -o "$B/o/Br_EncodeLZ.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/EncodeOptimal.olean" -c "$B/c/Br_EncodeOptimal.c" "src/Br/EncodeOptimal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_EncodeOptimal.c" -o "$B/o/Br_EncodeOptimal.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Encode.olean" -c "$B/c/Br_Encode.c" "src/Br/Encode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Encode.c" -o "$B/o/Br_Encode.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/ContextBook.olean" -c "$B/c/Br_ContextBook.c" "src/Br/ContextBook.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_ContextBook.c" -o "$B/o/Br_ContextBook.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/ContextMap.olean" -c "$B/c/Br_ContextMap.c" "src/Br/ContextMap.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_ContextMap.c" -o "$B/o/Br_ContextMap.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/ContextCluster.olean" -c "$B/c/Br_ContextCluster.c" "src/Br/ContextCluster.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_ContextCluster.c" -o "$B/o/Br_ContextCluster.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/ContextEncode.olean" -c "$B/c/Br_ContextEncode.c" "src/Br/ContextEncode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_ContextEncode.c" -o "$B/o/Br_ContextEncode.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Medium.olean" -c "$B/c/Br_Medium.c" "src/Br/Medium.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Medium.c" -o "$B/o/Br_Medium.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/FastTokens.olean" -c "$B/c/Br_FastTokens.c" "src/Br/FastTokens.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_FastTokens.c" -o "$B/o/Br_FastTokens.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/FastPrefix.olean" -c "$B/c/Br_FastPrefix.c" "src/Br/FastPrefix.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_FastPrefix.c" -o "$B/o/Br_FastPrefix.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/FastBlock.olean" -c "$B/c/Br_FastBlock.c" "src/Br/FastBlock.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_FastBlock.c" -o "$B/o/Br_FastBlock.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Fast.olean" -c "$B/c/Br_Fast.c" "src/Br/Fast.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Fast.c" -o "$B/o/Br_Fast.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/HqMatch.olean" -c "$B/c/Br_HqMatch.c" "src/Br/HqMatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_HqMatch.c" -o "$B/o/Br_HqMatch.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/HqCost.olean" -c "$B/c/Br_HqCost.c" "src/Br/HqCost.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_HqCost.c" -o "$B/o/Br_HqCost.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Optimal.olean" -c "$B/c/Br_Optimal.c" "src/Br/Optimal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Optimal.c" -o "$B/o/Br_Optimal.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Pack.olean" -c "$B/c/Br_Pack.c" "src/Br/Pack.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Pack.c" -o "$B/o/Br_Pack.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Entropy.olean" -c "$B/c/Br_Entropy.c" "src/Br/Entropy.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Entropy.c" -o "$B/o/Br_Entropy.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Decode.olean" -c "$B/c/Br_Decode.c" "src/Br/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Decode.c" -o "$B/o/Br_Decode.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Unix.olean" -c "$B/c/Br_Unix.c" "src/Br/Unix.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Unix.c" -o "$B/o/Br_Unix.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Args.olean" -c "$B/c/Br_Args.c" "src/Br/Args.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Args.c" -o "$B/o/Br_Args.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Command.olean" -c "$B/c/Br_Command.c" "src/Br/Command.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Command.c" -o "$B/o/Br_Command.o"
"$TC/bin/lean" -R src -o "$B/lean/Br/Main.olean" -c "$B/c/Br_Main.c" "src/Br/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Br_Main.c" -o "$B/o/Br_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Br_DictData.o" \
  "$B/o/Br_Words.o" \
  "$B/o/Br_Types.o" \
  "$B/o/Br_EncodeBits.o" \
  "$B/o/Br_EncodeCommand.o" \
  "$B/o/Br_EncodeHuffman.o" \
  "$B/o/Br_EncodeMath.o" \
  "$B/o/Br_EncodeContext.o" \
  "$B/o/Br_EncodeBlock.o" \
  "$B/o/Br_EncodeLZ.o" \
  "$B/o/Br_EncodeOptimal.o" \
  "$B/o/Br_Encode.o" \
  "$B/o/Br_ContextBook.o" \
  "$B/o/Br_ContextMap.o" \
  "$B/o/Br_ContextCluster.o" \
  "$B/o/Br_ContextEncode.o" \
  "$B/o/Br_Medium.o" \
  "$B/o/Br_FastTokens.o" \
  "$B/o/Br_FastPrefix.o" \
  "$B/o/Br_FastBlock.o" \
  "$B/o/Br_Fast.o" \
  "$B/o/Br_HqMatch.o" \
  "$B/o/Br_HqCost.o" \
  "$B/o/Br_Optimal.o" \
  "$B/o/Br_Pack.o" \
  "$B/o/Br_Entropy.o" \
  "$B/o/Br_Decode.o" \
  "$B/o/Br_Unix.o" \
  "$B/o/Br_Args.o" \
  "$B/o/Br_Command.o" \
  "$B/o/Br_Main.o" \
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
