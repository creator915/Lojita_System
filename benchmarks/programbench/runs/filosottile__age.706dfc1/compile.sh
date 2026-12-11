#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Age"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Types.olean" -c "$B/c/Age_Types.c" "src/Age/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Types.c" -o "$B/o/Age_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Plugin.olean" -c "$B/c/Age_Plugin.c" "src/Age/Plugin.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Plugin.c" -o "$B/o/Age_Plugin.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/CryptoHash.olean" -c "$B/c/Age_CryptoHash.c" "src/Age/CryptoHash.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_CryptoHash.c" -o "$B/o/Age_CryptoHash.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Native.olean" -c "$B/c/Age_Native.c" "src/Age/Native.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Native.c" -o "$B/o/Age_Native.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Format.olean" -c "$B/c/Age_Format.c" "src/Age/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Format.c" -o "$B/o/Age_Format.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Stream.olean" -c "$B/c/Age_Stream.c" "src/Age/Stream.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Stream.c" -o "$B/o/Age_Stream.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Runtime.olean" -c "$B/c/Age_Runtime.c" "src/Age/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Runtime.c" -o "$B/o/Age_Runtime.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Driver.olean" -c "$B/c/Age_Driver.c" "src/Age/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Driver.c" -o "$B/o/Age_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshRsa.olean" -c "$B/c/Age_SshRsa.c" "src/Age/SshRsa.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshRsa.c" -o "$B/o/Age_SshRsa.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshSha512.olean" -c "$B/c/Age_SshSha512.c" "src/Age/SshSha512.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshSha512.c" -o "$B/o/Age_SshSha512.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Ssh.olean" -c "$B/c/Age_Ssh.c" "src/Age/Ssh.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Ssh.c" -o "$B/o/Age_Ssh.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Keccak.olean" -c "$B/c/Age_Keccak.c" "src/Age/Keccak.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Keccak.c" -o "$B/o/Age_Keccak.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/P256.olean" -c "$B/c/Age_P256.c" "src/Age/P256.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_P256.c" -o "$B/o/Age_P256.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Hybrid.olean" -c "$B/c/Age_Hybrid.c" "src/Age/Hybrid.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Hybrid.c" -o "$B/o/Age_Hybrid.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshPem.olean" -c "$B/c/Age_SshPem.c" "src/Age/SshPem.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshPem.c" -o "$B/o/Age_SshPem.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshContainer.olean" -c "$B/c/Age_SshContainer.c" "src/Age/SshContainer.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshContainer.c" -o "$B/o/Age_SshContainer.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/KeyEd.olean" -c "$B/c/Age_KeyEd.c" "src/Age/KeyEd.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_KeyEd.c" -o "$B/o/Age_KeyEd.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/KeyCodec.olean" -c "$B/c/Age_KeyCodec.c" "src/Age/KeyCodec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_KeyCodec.c" -o "$B/o/Age_KeyCodec.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/CryptoX25519.olean" -c "$B/c/Age_CryptoX25519.c" "src/Age/CryptoX25519.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_CryptoX25519.c" -o "$B/o/Age_CryptoX25519.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/CryptoAEAD.olean" -c "$B/c/Age_CryptoAEAD.c" "src/Age/CryptoAEAD.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_CryptoAEAD.c" -o "$B/o/Age_CryptoAEAD.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Scrypt.olean" -c "$B/c/Age_Scrypt.c" "src/Age/Scrypt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Scrypt.c" -o "$B/o/Age_Scrypt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshLegacyMD5.olean" -c "$B/c/Age_SshLegacyMD5.c" "src/Age/SshLegacyMD5.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshLegacyMD5.c" -o "$B/o/Age_SshLegacyMD5.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/KeySSH.olean" -c "$B/c/Age_KeySSH.c" "src/Age/KeySSH.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_KeySSH.c" -o "$B/o/Age_KeySSH.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/KeyPrivate.olean" -c "$B/c/Age_KeyPrivate.c" "src/Age/KeyPrivate.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_KeyPrivate.c" -o "$B/o/Age_KeyPrivate.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshBlowfishPi.olean" -c "$B/c/Age_SshBlowfishPi.c" "src/Age/SshBlowfishPi.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshBlowfishPi.c" -o "$B/o/Age_SshBlowfishPi.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Cli.olean" -c "$B/c/Age_Cli.c" "src/Age/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Cli.c" -o "$B/o/Age_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshAES.olean" -c "$B/c/Age_SshAES.c" "src/Age/SshAES.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshAES.c" -o "$B/o/Age_SshAES.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshLegacyDER.olean" -c "$B/c/Age_SshLegacyDER.c" "src/Age/SshLegacyDER.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshLegacyDER.c" -o "$B/o/Age_SshLegacyDER.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshBcrypt.olean" -c "$B/c/Age_SshBcrypt.c" "src/Age/SshBcrypt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshBcrypt.c" -o "$B/o/Age_SshBcrypt.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshLegacyDES.olean" -c "$B/c/Age_SshLegacyDES.c" "src/Age/SshLegacyDES.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshLegacyDES.c" -o "$B/o/Age_SshLegacyDES.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/SshLegacyPem.olean" -c "$B/c/Age_SshLegacyPem.c" "src/Age/SshLegacyPem.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_SshLegacyPem.c" -o "$B/o/Age_SshLegacyPem.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/UnlockSSH.olean" -c "$B/c/Age_UnlockSSH.c" "src/Age/UnlockSSH.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_UnlockSSH.c" -o "$B/o/Age_UnlockSSH.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Keys.olean" -c "$B/c/Age_Keys.c" "src/Age/Keys.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Keys.c" -o "$B/o/Age_Keys.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Mlkem.olean" -c "$B/c/Age_Mlkem.c" "src/Age/Mlkem.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Mlkem.c" -o "$B/o/Age_Mlkem.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Crypto.olean" -c "$B/c/Age_Crypto.c" "src/Age/Crypto.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Crypto.c" -o "$B/o/Age_Crypto.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Age/Main.olean" -c "$B/c/Age_Main.c" "src/Age/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Age_Main.c" -o "$B/o/Age_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Age_Types.o" \
  "$B/o/Age_Plugin.o" \
  "$B/o/Age_CryptoHash.o" \
  "$B/o/Age_Native.o" \
  "$B/o/Age_Format.o" \
  "$B/o/Age_Stream.o" \
  "$B/o/Age_Runtime.o" \
  "$B/o/Age_Driver.o" \
  "$B/o/Age_SshRsa.o" \
  "$B/o/Age_SshSha512.o" \
  "$B/o/Age_Ssh.o" \
  "$B/o/Age_Keccak.o" \
  "$B/o/Age_P256.o" \
  "$B/o/Age_Hybrid.o" \
  "$B/o/Age_SshPem.o" \
  "$B/o/Age_SshContainer.o" \
  "$B/o/Age_KeyEd.o" \
  "$B/o/Age_KeyCodec.o" \
  "$B/o/Age_CryptoX25519.o" \
  "$B/o/Age_CryptoAEAD.o" \
  "$B/o/Age_Scrypt.o" \
  "$B/o/Age_SshLegacyMD5.o" \
  "$B/o/Age_KeySSH.o" \
  "$B/o/Age_KeyPrivate.o" \
  "$B/o/Age_SshBlowfishPi.o" \
  "$B/o/Age_Cli.o" \
  "$B/o/Age_SshAES.o" \
  "$B/o/Age_SshLegacyDER.o" \
  "$B/o/Age_SshBcrypt.o" \
  "$B/o/Age_SshLegacyDES.o" \
  "$B/o/Age_SshLegacyPem.o" \
  "$B/o/Age_UnlockSSH.o" \
  "$B/o/Age_Keys.o" \
  "$B/o/Age_Mlkem.o" \
  "$B/o/Age_Crypto.o" \
  "$B/o/Age_Main.o" \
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
