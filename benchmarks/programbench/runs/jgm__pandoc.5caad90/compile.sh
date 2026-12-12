#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Quill"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Types.olean" -c "$B/c/Quill_Types.c" "src/Quill/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Types.c" -o "$B/o/Quill_Types.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Filters.olean" -c "$B/c/Quill_Filters.c" "src/Quill/Filters.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Filters.c" -o "$B/o/Quill_Filters.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Wire.olean" -c "$B/c/Quill_Wire.c" "src/Quill/Wire.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Wire.c" -o "$B/o/Quill_Wire.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Messages.olean" -c "$B/c/Quill_Messages.c" "src/Quill/Messages.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Messages.c" -o "$B/o/Quill_Messages.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Catalog.olean" -c "$B/c/Quill_Catalog.c" "src/Quill/Catalog.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Catalog.c" -o "$B/o/Quill_Catalog.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Cli.olean" -c "$B/c/Quill_Cli.c" "src/Quill/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Cli.c" -o "$B/o/Quill_Cli.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Media.olean" -c "$B/c/Quill_Media.c" "src/Quill/Media.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Media.c" -o "$B/o/Quill_Media.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Driver.olean" -c "$B/c/Quill_Driver.c" "src/Quill/Driver.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Driver.c" -o "$B/o/Quill_Driver.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Biblio.olean" -c "$B/c/Quill_Biblio.c" "src/Quill/Biblio.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Biblio.c" -o "$B/o/Quill_Biblio.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Inline.olean" -c "$B/c/Quill_Inline.c" "src/Quill/Inline.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Inline.c" -o "$B/o/Quill_Inline.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Html.olean" -c "$B/c/Quill_Html.c" "src/Quill/Html.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Html.c" -o "$B/o/Quill_Html.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Text.olean" -c "$B/c/Quill_Text.c" "src/Quill/Text.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Text.c" -o "$B/o/Quill_Text.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Notebook.olean" -c "$B/c/Quill_Notebook.c" "src/Quill/Notebook.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Notebook.c" -o "$B/o/Quill_Notebook.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Markdown.olean" -c "$B/c/Quill_Markdown.c" "src/Quill/Markdown.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Markdown.c" -o "$B/o/Quill_Markdown.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Metadata.olean" -c "$B/c/Quill_Metadata.c" "src/Quill/Metadata.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Metadata.c" -o "$B/o/Quill_Metadata.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Write.olean" -c "$B/c/Quill_Write.c" "src/Quill/Write.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Write.c" -o "$B/o/Quill_Write.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Template.olean" -c "$B/c/Quill_Template.c" "src/Quill/Template.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Template.c" -o "$B/o/Quill_Template.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Highlight.olean" -c "$B/c/Quill_Highlight.c" "src/Quill/Highlight.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Highlight.c" -o "$B/o/Quill_Highlight.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Read.olean" -c "$B/c/Quill_Read.c" "src/Quill/Read.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Read.c" -o "$B/o/Quill_Read.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Native.olean" -c "$B/c/Quill_Native.c" "src/Quill/Native.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Native.c" -o "$B/o/Quill_Native.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Extra.olean" -c "$B/c/Quill_Extra.c" "src/Quill/Extra.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Extra.c" -o "$B/o/Quill_Extra.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Convert.olean" -c "$B/c/Quill_Convert.c" "src/Quill/Convert.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Convert.c" -o "$B/o/Quill_Convert.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Quill/Main.olean" -c "$B/c/Quill_Main.c" "src/Quill/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Quill_Main.c" -o "$B/o/Quill_Main.o"
"$TC/bin/lean" -DmaxRecDepth=4096 -DmaxHeartbeats=800000 -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Quill_Types.o" \
  "$B/o/Quill_Filters.o" \
  "$B/o/Quill_Wire.o" \
  "$B/o/Quill_Messages.o" \
  "$B/o/Quill_Catalog.o" \
  "$B/o/Quill_Cli.o" \
  "$B/o/Quill_Media.o" \
  "$B/o/Quill_Driver.o" \
  "$B/o/Quill_Biblio.o" \
  "$B/o/Quill_Inline.o" \
  "$B/o/Quill_Html.o" \
  "$B/o/Quill_Text.o" \
  "$B/o/Quill_Notebook.o" \
  "$B/o/Quill_Markdown.o" \
  "$B/o/Quill_Metadata.o" \
  "$B/o/Quill_Write.o" \
  "$B/o/Quill_Template.o" \
  "$B/o/Quill_Highlight.o" \
  "$B/o/Quill_Read.o" \
  "$B/o/Quill_Native.o" \
  "$B/o/Quill_Extra.o" \
  "$B/o/Quill_Convert.o" \
  "$B/o/Quill_Main.o" \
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
