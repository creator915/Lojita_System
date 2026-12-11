#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Dutree"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Types.olean" -c "$B/c/Dutree_Types.c" "src/Dutree/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Types.c" -o "$B/o/Dutree_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Colors.olean" -c "$B/c/Dutree_Colors.c" "src/Dutree/Colors.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Colors.c" -o "$B/o/Dutree_Colors.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/TextWidth.olean" -c "$B/c/Dutree_TextWidth.c" "src/Dutree/TextWidth.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_TextWidth.c" -o "$B/o/Dutree_TextWidth.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Runtime.olean" -c "$B/c/Dutree_Runtime.c" "src/Dutree/Runtime.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Runtime.c" -o "$B/o/Dutree_Runtime.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Order.olean" -c "$B/c/Dutree_Order.c" "src/Dutree/Order.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Order.c" -o "$B/o/Dutree_Order.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/OrderLaws.olean" -c "$B/c/Dutree_OrderLaws.c" "src/Dutree/OrderLaws.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_OrderLaws.c" -o "$B/o/Dutree_OrderLaws.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Render.olean" -c "$B/c/Dutree_Render.c" "src/Dutree/Render.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Render.c" -o "$B/o/Dutree_Render.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Cli.olean" -c "$B/c/Dutree_Cli.c" "src/Dutree/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Cli.c" -o "$B/o/Dutree_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Prepare.olean" -c "$B/c/Dutree_Prepare.c" "src/Dutree/Prepare.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Prepare.c" -o "$B/o/Dutree_Prepare.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Scan.olean" -c "$B/c/Dutree_Scan.c" "src/Dutree/Scan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Scan.c" -o "$B/o/Dutree_Scan.o"
"$TC/bin/lean" -R src -o "$B/lean/Dutree/Main.olean" -c "$B/c/Dutree_Main.c" "src/Dutree/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Dutree_Main.c" -o "$B/o/Dutree_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Dutree_Types.o" \
  "$B/o/Dutree_Colors.o" \
  "$B/o/Dutree_TextWidth.o" \
  "$B/o/Dutree_Runtime.o" \
  "$B/o/Dutree_Order.o" \
  "$B/o/Dutree_OrderLaws.o" \
  "$B/o/Dutree_Render.o" \
  "$B/o/Dutree_Cli.o" \
  "$B/o/Dutree_Prepare.o" \
  "$B/o/Dutree_Scan.o" \
  "$B/o/Dutree_Main.o" \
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
