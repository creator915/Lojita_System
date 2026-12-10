#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Sloth"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Types.olean" -c "$B/c/Sloth_Types.c" "src/Sloth/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Types.c" -o "$B/o/Sloth_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Frames.olean" -c "$B/c/Sloth_Frames.c" "src/Sloth/Frames.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Frames.c" -o "$B/o/Sloth_Frames.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Driver.olean" -c "$B/c/Sloth_Driver.c" "src/Sloth/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Driver.c" -o "$B/o/Sloth_Driver.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/CLI.olean" -c "$B/c/Sloth_CLI.c" "src/Sloth/CLI.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_CLI.c" -o "$B/o/Sloth_CLI.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/DebugChars.olean" -c "$B/c/Sloth_DebugChars.c" "src/Sloth/DebugChars.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_DebugChars.c" -o "$B/o/Sloth_DebugChars.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/ModelText.olean" -c "$B/c/Sloth_ModelText.c" "src/Sloth/ModelText.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_ModelText.c" -o "$B/o/Sloth_ModelText.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Mtl.olean" -c "$B/c/Sloth_Mtl.c" "src/Sloth/Mtl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Mtl.c" -o "$B/o/Sloth_Mtl.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Obj.olean" -c "$B/c/Sloth_Obj.c" "src/Sloth/Obj.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Obj.c" -o "$B/o/Sloth_Obj.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Stl.olean" -c "$B/c/Sloth_Stl.c" "src/Sloth/Stl.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Stl.c" -o "$B/o/Sloth_Stl.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Model.olean" -c "$B/c/Sloth_Model.c" "src/Sloth/Model.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Model.c" -o "$B/o/Sloth_Model.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Raster.olean" -c "$B/c/Sloth_Raster.c" "src/Sloth/Raster.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Raster.c" -o "$B/o/Sloth_Raster.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Terminal.olean" -c "$B/c/Sloth_Terminal.c" "src/Sloth/Terminal.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Terminal.c" -o "$B/o/Sloth_Terminal.o"
"$TC/bin/lean" -R src -o "$B/lean/Sloth/Main.olean" -c "$B/c/Sloth_Main.c" "src/Sloth/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Sloth_Main.c" -o "$B/o/Sloth_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Sloth_Types.o" \
  "$B/o/Sloth_Frames.o" \
  "$B/o/Sloth_Driver.o" \
  "$B/o/Sloth_CLI.o" \
  "$B/o/Sloth_DebugChars.o" \
  "$B/o/Sloth_ModelText.o" \
  "$B/o/Sloth_Mtl.o" \
  "$B/o/Sloth_Obj.o" \
  "$B/o/Sloth_Stl.o" \
  "$B/o/Sloth_Model.o" \
  "$B/o/Sloth_Raster.o" \
  "$B/o/Sloth_Terminal.o" \
  "$B/o/Sloth_Main.o" \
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
