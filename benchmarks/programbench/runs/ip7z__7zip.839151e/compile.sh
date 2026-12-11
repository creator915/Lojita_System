#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Seven"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Filters.olean" -c "$B/c/Seven_Filters.c" "src/Seven/Filters.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Filters.c" -o "$B/o/Seven_Filters.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Types.olean" -c "$B/c/Seven_Types.c" "src/Seven/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Types.c" -o "$B/o/Seven_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZstdEntropy.olean" -c "$B/c/Seven_ZstdEntropy.c" "src/Seven/ZstdEntropy.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZstdEntropy.c" -o "$B/o/Seven_ZstdEntropy.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZstdLiterals.olean" -c "$B/c/Seven_ZstdLiterals.c" "src/Seven/ZstdLiterals.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZstdLiterals.c" -o "$B/o/Seven_ZstdLiterals.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZstdBlocks.olean" -c "$B/c/Seven_ZstdBlocks.c" "src/Seven/ZstdBlocks.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZstdBlocks.c" -o "$B/o/Seven_ZstdBlocks.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Zstd.olean" -c "$B/c/Seven_Zstd.c" "src/Seven/Zstd.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Zstd.c" -o "$B/o/Seven_Zstd.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Aes.olean" -c "$B/c/Seven_Aes.c" "src/Seven/Aes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Aes.c" -o "$B/o/Seven_Aes.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/HashCore.olean" -c "$B/c/Seven_HashCore.c" "src/Seven/HashCore.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_HashCore.c" -o "$B/o/Seven_HashCore.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/SevenKdf.olean" -c "$B/c/Seven_SevenKdf.c" "src/Seven/SevenKdf.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_SevenKdf.c" -o "$B/o/Seven_SevenKdf.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Crypt.olean" -c "$B/c/Seven_Crypt.c" "src/Seven/Crypt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Crypt.c" -o "$B/o/Seven_Crypt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZipProtection.olean" -c "$B/c/Seven_ZipProtection.c" "src/Seven/ZipProtection.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZipProtection.c" -o "$B/o/Seven_ZipProtection.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Match.olean" -c "$B/c/Seven_Match.c" "src/Seven/Match.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Match.c" -o "$B/o/Seven_Match.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/UpdatePolicy.olean" -c "$B/c/Seven_UpdatePolicy.c" "src/Seven/UpdatePolicy.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_UpdatePolicy.c" -o "$B/o/Seven_UpdatePolicy.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Cli.olean" -c "$B/c/Seven_Cli.c" "src/Seven/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Cli.c" -o "$B/o/Seven_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Lz.olean" -c "$B/c/Seven_Lz.c" "src/Seven/Lz.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Lz.c" -o "$B/o/Seven_Lz.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/FlateBits.olean" -c "$B/c/Seven_FlateBits.c" "src/Seven/FlateBits.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_FlateBits.c" -o "$B/o/Seven_FlateBits.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Inflate.olean" -c "$B/c/Seven_Inflate.c" "src/Seven/Inflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Inflate.c" -o "$B/o/Seven_Inflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Stream.olean" -c "$B/c/Seven_Stream.c" "src/Seven/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Stream.c" -o "$B/o/Seven_Stream.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/LZ.olean" -c "$B/c/Seven_LZ.c" "src/Seven/LZ.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_LZ.c" -o "$B/o/Seven_LZ.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Deflate.olean" -c "$B/c/Seven_Deflate.c" "src/Seven/Deflate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Deflate.c" -o "$B/o/Seven_Deflate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Bzip.olean" -c "$B/c/Seven_Bzip.c" "src/Seven/Bzip.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Bzip.c" -o "$B/o/Seven_Bzip.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Xz.olean" -c "$B/c/Seven_Xz.c" "src/Seven/Xz.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Xz.c" -o "$B/o/Seven_Xz.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZipCodecs.olean" -c "$B/c/Seven_ZipCodecs.c" "src/Seven/ZipCodecs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZipCodecs.c" -o "$B/o/Seven_ZipCodecs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZipTime.olean" -c "$B/c/Seven_ZipTime.c" "src/Seven/ZipTime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZipTime.c" -o "$B/o/Seven_ZipTime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZipMeta.olean" -c "$B/c/Seven_ZipMeta.c" "src/Seven/ZipMeta.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZipMeta.c" -o "$B/o/Seven_ZipMeta.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZipDirectory.olean" -c "$B/c/Seven_ZipDirectory.c" "src/Seven/ZipDirectory.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZipDirectory.c" -o "$B/o/Seven_ZipDirectory.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZipRead.olean" -c "$B/c/Seven_ZipRead.c" "src/Seven/ZipRead.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZipRead.c" -o "$B/o/Seven_ZipRead.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/CabMeta.olean" -c "$B/c/Seven_CabMeta.c" "src/Seven/CabMeta.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_CabMeta.c" -o "$B/o/Seven_CabMeta.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/CabBlocks.olean" -c "$B/c/Seven_CabBlocks.c" "src/Seven/CabBlocks.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_CabBlocks.c" -o "$B/o/Seven_CabBlocks.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/CabLzxCodes.olean" -c "$B/c/Seven_CabLzxCodes.c" "src/Seven/CabLzxCodes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_CabLzxCodes.c" -o "$B/o/Seven_CabLzxCodes.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/CabLzx.olean" -c "$B/c/Seven_CabLzx.c" "src/Seven/CabLzx.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_CabLzx.c" -o "$B/o/Seven_CabLzx.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Cab.olean" -c "$B/c/Seven_Cab.c" "src/Seven/Cab.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Cab.c" -o "$B/o/Seven_Cab.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Fs.olean" -c "$B/c/Seven_Fs.c" "src/Seven/Fs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Fs.c" -o "$B/o/Seven_Fs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ExtractFs.olean" -c "$B/c/Seven_ExtractFs.c" "src/Seven/ExtractFs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ExtractFs.c" -o "$B/o/Seven_ExtractFs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/FilterSpec.olean" -c "$B/c/Seven_FilterSpec.c" "src/Seven/FilterSpec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_FilterSpec.c" -o "$B/o/Seven_FilterSpec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ReadUI.olean" -c "$B/c/Seven_ReadUI.c" "src/Seven/ReadUI.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ReadUI.c" -o "$B/o/Seven_ReadUI.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Signature.olean" -c "$B/c/Seven_Signature.c" "src/Seven/Signature.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Signature.c" -o "$B/o/Seven_Signature.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ArcBase.olean" -c "$B/c/Seven_ArcBase.c" "src/Seven/ArcBase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ArcBase.c" -o "$B/o/Seven_ArcBase.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Display.olean" -c "$B/c/Seven_Display.c" "src/Seven/Display.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Display.c" -o "$B/o/Seven_Display.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Console.olean" -c "$B/c/Seven_Console.c" "src/Seven/Console.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Console.c" -o "$B/o/Seven_Console.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Hash.olean" -c "$B/c/Seven_Hash.c" "src/Seven/Hash.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Hash.c" -o "$B/o/Seven_Hash.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Digests.olean" -c "$B/c/Seven_Digests.c" "src/Seven/Digests.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Digests.c" -o "$B/o/Seven_Digests.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Update.olean" -c "$B/c/Seven_Update.c" "src/Seven/Update.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Update.c" -o "$B/o/Seven_Update.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Tar.olean" -c "$B/c/Seven_Tar.c" "src/Seven/Tar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Tar.c" -o "$B/o/Seven_Tar.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZstdArchive.olean" -c "$B/c/Seven_ZstdArchive.c" "src/Seven/ZstdArchive.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZstdArchive.c" -o "$B/o/Seven_ZstdArchive.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Read.olean" -c "$B/c/Seven_Read.c" "src/Seven/Read.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Read.c" -o "$B/o/Seven_Read.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/SevenZ.olean" -c "$B/c/Seven_SevenZ.c" "src/Seven/SevenZ.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_SevenZ.c" -o "$B/o/Seven_SevenZ.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Flate.olean" -c "$B/c/Seven_Flate.c" "src/Seven/Flate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Flate.c" -o "$B/o/Seven_Flate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/ZipWrite.olean" -c "$B/c/Seven_ZipWrite.c" "src/Seven/ZipWrite.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_ZipWrite.c" -o "$B/o/Seven_ZipWrite.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Zip.olean" -c "$B/c/Seven_Zip.c" "src/Seven/Zip.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Zip.c" -o "$B/o/Seven_Zip.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Codecs.olean" -c "$B/c/Seven_Codecs.c" "src/Seven/Codecs.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Codecs.c" -o "$B/o/Seven_Codecs.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Bench.olean" -c "$B/c/Seven_Bench.c" "src/Seven/Bench.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Bench.c" -o "$B/o/Seven_Bench.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Seven/Main.olean" -c "$B/c/Seven_Main.c" "src/Seven/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Seven_Main.c" -o "$B/o/Seven_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Seven_Filters.o" \
  "$B/o/Seven_Types.o" \
  "$B/o/Seven_ZstdEntropy.o" \
  "$B/o/Seven_ZstdLiterals.o" \
  "$B/o/Seven_ZstdBlocks.o" \
  "$B/o/Seven_Zstd.o" \
  "$B/o/Seven_Aes.o" \
  "$B/o/Seven_HashCore.o" \
  "$B/o/Seven_SevenKdf.o" \
  "$B/o/Seven_Crypt.o" \
  "$B/o/Seven_ZipProtection.o" \
  "$B/o/Seven_Match.o" \
  "$B/o/Seven_UpdatePolicy.o" \
  "$B/o/Seven_Cli.o" \
  "$B/o/Seven_Lz.o" \
  "$B/o/Seven_FlateBits.o" \
  "$B/o/Seven_Inflate.o" \
  "$B/o/Seven_Stream.o" \
  "$B/o/Seven_LZ.o" \
  "$B/o/Seven_Deflate.o" \
  "$B/o/Seven_Bzip.o" \
  "$B/o/Seven_Xz.o" \
  "$B/o/Seven_ZipCodecs.o" \
  "$B/o/Seven_ZipTime.o" \
  "$B/o/Seven_ZipMeta.o" \
  "$B/o/Seven_ZipDirectory.o" \
  "$B/o/Seven_ZipRead.o" \
  "$B/o/Seven_CabMeta.o" \
  "$B/o/Seven_CabBlocks.o" \
  "$B/o/Seven_CabLzxCodes.o" \
  "$B/o/Seven_CabLzx.o" \
  "$B/o/Seven_Cab.o" \
  "$B/o/Seven_Fs.o" \
  "$B/o/Seven_ExtractFs.o" \
  "$B/o/Seven_FilterSpec.o" \
  "$B/o/Seven_ReadUI.o" \
  "$B/o/Seven_Signature.o" \
  "$B/o/Seven_ArcBase.o" \
  "$B/o/Seven_Display.o" \
  "$B/o/Seven_Console.o" \
  "$B/o/Seven_Hash.o" \
  "$B/o/Seven_Digests.o" \
  "$B/o/Seven_Update.o" \
  "$B/o/Seven_Tar.o" \
  "$B/o/Seven_ZstdArchive.o" \
  "$B/o/Seven_Read.o" \
  "$B/o/Seven_SevenZ.o" \
  "$B/o/Seven_Flate.o" \
  "$B/o/Seven_ZipWrite.o" \
  "$B/o/Seven_Zip.o" \
  "$B/o/Seven_Codecs.o" \
  "$B/o/Seven_Bench.o" \
  "$B/o/Seven_Main.o" \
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
