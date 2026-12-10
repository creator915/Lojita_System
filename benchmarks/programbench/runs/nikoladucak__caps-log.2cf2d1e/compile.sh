#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/CapsLog"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Types.olean" -c "$B/c/CapsLog_Types.c" "src/CapsLog/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Types.c" -o "$B/o/CapsLog_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Calendar.olean" -c "$B/c/CapsLog_Calendar.c" "src/CapsLog/Calendar.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Calendar.c" -o "$B/o/CapsLog_Calendar.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Aes.olean" -c "$B/c/CapsLog_Aes.c" "src/CapsLog/Aes.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Aes.c" -o "$B/o/CapsLog_Aes.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/LogIndex.olean" -c "$B/c/CapsLog_LogIndex.c" "src/CapsLog/LogIndex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_LogIndex.c" -o "$B/o/CapsLog_LogIndex.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/ScreenTheme.olean" -c "$B/c/CapsLog_ScreenTheme.c" "src/CapsLog/ScreenTheme.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_ScreenTheme.c" -o "$B/o/CapsLog_ScreenTheme.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Frame.olean" -c "$B/c/CapsLog_Frame.c" "src/CapsLog/Frame.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Frame.c" -o "$B/o/CapsLog_Frame.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Screen.olean" -c "$B/c/CapsLog_Screen.c" "src/CapsLog/Screen.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Screen.c" -o "$B/o/CapsLog_Screen.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Annual.olean" -c "$B/c/CapsLog_Annual.c" "src/CapsLog/Annual.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Annual.c" -o "$B/o/CapsLog_Annual.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Process.olean" -c "$B/c/CapsLog_Process.c" "src/CapsLog/Process.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Process.c" -o "$B/o/CapsLog_Process.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Effects.olean" -c "$B/c/CapsLog_Effects.c" "src/CapsLog/Effects.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Effects.c" -o "$B/o/CapsLog_Effects.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Files.olean" -c "$B/c/CapsLog_Files.c" "src/CapsLog/Files.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Files.c" -o "$B/o/CapsLog_Files.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Vault.olean" -c "$B/c/CapsLog_Vault.c" "src/CapsLog/Vault.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Vault.c" -o "$B/o/CapsLog_Vault.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Options.olean" -c "$B/c/CapsLog_Options.c" "src/CapsLog/Options.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Options.c" -o "$B/o/CapsLog_Options.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Runner.olean" -c "$B/c/CapsLog_Runner.c" "src/CapsLog/Runner.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Runner.c" -o "$B/o/CapsLog_Runner.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Sha512.olean" -c "$B/c/CapsLog_Sha512.c" "src/CapsLog/Sha512.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Sha512.c" -o "$B/o/CapsLog_Sha512.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/LocalTime.olean" -c "$B/c/CapsLog_LocalTime.c" "src/CapsLog/LocalTime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_LocalTime.c" -o "$B/o/CapsLog_LocalTime.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Terminal.olean" -c "$B/c/CapsLog_Terminal.c" "src/CapsLog/Terminal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Terminal.c" -o "$B/o/CapsLog_Terminal.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Crypto.olean" -c "$B/c/CapsLog_Crypto.c" "src/CapsLog/Crypto.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Crypto.c" -o "$B/o/CapsLog_Crypto.o"
"$TC/bin/lean" -R src -o "$B/lean/CapsLog/Main.olean" -c "$B/c/CapsLog_Main.c" "src/CapsLog/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/CapsLog_Main.c" -o "$B/o/CapsLog_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/CapsLog_Types.o" \
  "$B/o/CapsLog_Calendar.o" \
  "$B/o/CapsLog_Aes.o" \
  "$B/o/CapsLog_LogIndex.o" \
  "$B/o/CapsLog_ScreenTheme.o" \
  "$B/o/CapsLog_Frame.o" \
  "$B/o/CapsLog_Screen.o" \
  "$B/o/CapsLog_Annual.o" \
  "$B/o/CapsLog_Process.o" \
  "$B/o/CapsLog_Effects.o" \
  "$B/o/CapsLog_Files.o" \
  "$B/o/CapsLog_Vault.o" \
  "$B/o/CapsLog_Options.o" \
  "$B/o/CapsLog_Runner.o" \
  "$B/o/CapsLog_Sha512.o" \
  "$B/o/CapsLog_LocalTime.o" \
  "$B/o/CapsLog_Terminal.o" \
  "$B/o/CapsLog_Crypto.o" \
  "$B/o/CapsLog_Main.o" \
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
