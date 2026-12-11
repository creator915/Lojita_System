#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Ztool"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Types.olean" -c "$B/c/Ztool_Types.c" "src/Ztool/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Types.c" -o "$B/o/Ztool_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Fs.olean" -c "$B/c/Ztool_Fs.c" "src/Ztool/Fs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Fs.c" -o "$B/o/Ztool_Fs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Display.olean" -c "$B/c/Ztool_Display.c" "src/Ztool/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Display.c" -o "$B/o/Ztool_Display.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Params.olean" -c "$B/c/Ztool_Params.c" "src/Ztool/Params.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Params.c" -o "$B/o/Ztool_Params.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Files.olean" -c "$B/c/Ztool_Files.c" "src/Ztool/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Files.c" -o "$B/o/Ztool_Files.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Entropy.olean" -c "$B/c/Ztool_Entropy.c" "src/Ztool/Entropy.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Entropy.c" -o "$B/o/Ztool_Entropy.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Literals.olean" -c "$B/c/Ztool_Literals.c" "src/Ztool/Literals.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Literals.c" -o "$B/o/Ztool_Literals.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Sequences.olean" -c "$B/c/Ztool_Sequences.c" "src/Ztool/Sequences.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Sequences.c" -o "$B/o/Ztool_Sequences.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Decode.olean" -c "$B/c/Ztool_Decode.c" "src/Ztool/Decode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Decode.c" -o "$B/o/Ztool_Decode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Gzip.olean" -c "$B/c/Ztool_Gzip.c" "src/Ztool/Gzip.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Gzip.c" -o "$B/o/Ztool_Gzip.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/LzRange.olean" -c "$B/c/Ztool_LzRange.c" "src/Ztool/LzRange.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_LzRange.c" -o "$B/o/Ztool_LzRange.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/LzPayload.olean" -c "$B/c/Ztool_LzPayload.c" "src/Ztool/LzPayload.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_LzPayload.c" -o "$B/o/Ztool_LzPayload.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/LzCheck.olean" -c "$B/c/Ztool_LzCheck.c" "src/Ztool/LzCheck.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_LzCheck.c" -o "$B/o/Ztool_LzCheck.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/LzFilters.olean" -c "$B/c/Ztool_LzFilters.c" "src/Ztool/LzFilters.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_LzFilters.c" -o "$B/o/Ztool_LzFilters.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Lzma.olean" -c "$B/c/Ztool_Lzma.c" "src/Ztool/Lzma.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Lzma.c" -o "$B/o/Ztool_Lzma.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Format.olean" -c "$B/c/Ztool_Format.c" "src/Ztool/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Format.c" -o "$B/o/Ztool_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Driver.olean" -c "$B/c/Ztool_Driver.c" "src/Ztool/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Driver.c" -o "$B/o/Ztool_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/TrainEntropy.olean" -c "$B/c/Ztool_TrainEntropy.c" "src/Ztool/TrainEntropy.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_TrainEntropy.c" -o "$B/o/Ztool_TrainEntropy.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/TrainCorpus.olean" -c "$B/c/Ztool_TrainCorpus.c" "src/Ztool/TrainCorpus.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_TrainCorpus.c" -o "$B/o/Ztool_TrainCorpus.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/TrainCover.olean" -c "$B/c/Ztool_TrainCover.c" "src/Ztool/TrainCover.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_TrainCover.c" -o "$B/o/Ztool_TrainCover.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/TrainBuilder.olean" -c "$B/c/Ztool_TrainBuilder.c" "src/Ztool/TrainBuilder.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_TrainBuilder.c" -o "$B/o/Ztool_TrainBuilder.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/EncBits.olean" -c "$B/c/Ztool_EncBits.c" "src/Ztool/EncBits.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_EncBits.c" -o "$B/o/Ztool_EncBits.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/SeqEncode.olean" -c "$B/c/Ztool_SeqEncode.c" "src/Ztool/SeqEncode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_SeqEncode.c" -o "$B/o/Ztool_SeqEncode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/HuffBits.olean" -c "$B/c/Ztool_HuffBits.c" "src/Ztool/HuffBits.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_HuffBits.c" -o "$B/o/Ztool_HuffBits.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/HuffTree.olean" -c "$B/c/Ztool_HuffTree.c" "src/Ztool/HuffTree.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_HuffTree.c" -o "$B/o/Ztool_HuffTree.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/HuffFse.olean" -c "$B/c/Ztool_HuffFse.c" "src/Ztool/HuffFse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_HuffFse.c" -o "$B/o/Ztool_HuffFse.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/HuffEnc.olean" -c "$B/c/Ztool_HuffEnc.c" "src/Ztool/HuffEnc.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_HuffEnc.c" -o "$B/o/Ztool_HuffEnc.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Encode.olean" -c "$B/c/Ztool_Encode.c" "src/Ztool/Encode.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Encode.c" -o "$B/o/Ztool_Encode.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Help.olean" -c "$B/c/Ztool_Help.c" "src/Ztool/Help.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Help.c" -o "$B/o/Ztool_Help.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Cli.olean" -c "$B/c/Ztool_Cli.c" "src/Ztool/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Cli.c" -o "$B/o/Ztool_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Train.olean" -c "$B/c/Ztool_Train.c" "src/Ztool/Train.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Train.c" -o "$B/o/Ztool_Train.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Listing.olean" -c "$B/c/Ztool_Listing.c" "src/Ztool/Listing.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Listing.c" -o "$B/o/Ztool_Listing.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Bench.olean" -c "$B/c/Ztool_Bench.c" "src/Ztool/Bench.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Bench.c" -o "$B/o/Ztool_Bench.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Ztool/Main.olean" -c "$B/c/Ztool_Main.c" "src/Ztool/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Ztool_Main.c" -o "$B/o/Ztool_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Ztool_Types.o" \
  "$B/o/Ztool_Fs.o" \
  "$B/o/Ztool_Display.o" \
  "$B/o/Ztool_Params.o" \
  "$B/o/Ztool_Files.o" \
  "$B/o/Ztool_Entropy.o" \
  "$B/o/Ztool_Literals.o" \
  "$B/o/Ztool_Sequences.o" \
  "$B/o/Ztool_Decode.o" \
  "$B/o/Ztool_Gzip.o" \
  "$B/o/Ztool_LzRange.o" \
  "$B/o/Ztool_LzPayload.o" \
  "$B/o/Ztool_LzCheck.o" \
  "$B/o/Ztool_LzFilters.o" \
  "$B/o/Ztool_Lzma.o" \
  "$B/o/Ztool_Format.o" \
  "$B/o/Ztool_Driver.o" \
  "$B/o/Ztool_TrainEntropy.o" \
  "$B/o/Ztool_TrainCorpus.o" \
  "$B/o/Ztool_TrainCover.o" \
  "$B/o/Ztool_TrainBuilder.o" \
  "$B/o/Ztool_EncBits.o" \
  "$B/o/Ztool_SeqEncode.o" \
  "$B/o/Ztool_HuffBits.o" \
  "$B/o/Ztool_HuffTree.o" \
  "$B/o/Ztool_HuffFse.o" \
  "$B/o/Ztool_HuffEnc.o" \
  "$B/o/Ztool_Encode.o" \
  "$B/o/Ztool_Help.o" \
  "$B/o/Ztool_Cli.o" \
  "$B/o/Ztool_Train.o" \
  "$B/o/Ztool_Listing.o" \
  "$B/o/Ztool_Bench.o" \
  "$B/o/Ztool_Main.o" \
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
