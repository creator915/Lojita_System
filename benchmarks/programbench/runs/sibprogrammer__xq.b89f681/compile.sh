#!/bin/sh
set -eu
TC=/opt/lojita/toolchain
SDK=/opt/lojita/sdk/.lake/build
B=/tmp/lojita_pb_build
rm -rf "$B"
mkdir -p "$B/lean" "$B/c" "$B/o"
mkdir -p "$B/lean/Xq"
export LEAN_PATH="$B/lean:$SDK/lib/lean:$TC/lib/lean"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Types.olean" -c "$B/c/Xq_Types.c" "src/Xq/Types.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Types.c" -o "$B/o/Xq_Types.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/CssDom.olean" -c "$B/c/Xq_CssDom.c" "src/Xq/CssDom.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_CssDom.c" -o "$B/o/Xq_CssDom.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/CharMap.olean" -c "$B/c/Xq_CharMap.c" "src/Xq/CharMap.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_CharMap.c" -o "$B/o/Xq_CharMap.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Format.olean" -c "$B/c/Xq_Format.c" "src/Xq/Format.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Format.c" -o "$B/o/Xq_Format.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Scan.olean" -c "$B/c/Xq_Scan.c" "src/Xq/Scan.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Scan.c" -o "$B/o/Xq_Scan.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Json.olean" -c "$B/c/Xq_Json.c" "src/Xq/Json.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Json.c" -o "$B/o/Xq_Json.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/JsonFmt.olean" -c "$B/c/Xq_JsonFmt.c" "src/Xq/JsonFmt.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_JsonFmt.c" -o "$B/o/Xq_JsonFmt.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XCase.olean" -c "$B/c/Xq_XCase.c" "src/Xq/XCase.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XCase.c" -o "$B/o/Xq_XCase.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XmlLex.olean" -c "$B/c/Xq_XmlLex.c" "src/Xq/XmlLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XmlLex.c" -o "$B/o/Xq_XmlLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XmlNames.olean" -c "$B/c/Xq_XmlNames.c" "src/Xq/XmlNames.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XmlNames.c" -o "$B/o/Xq_XmlNames.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XNav.olean" -c "$B/c/Xq_XNav.c" "src/Xq/XNav.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XNav.c" -o "$B/o/Xq_XNav.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XParse.olean" -c "$B/c/Xq_XParse.c" "src/Xq/XParse.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XParse.c" -o "$B/o/Xq_XParse.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/CssMatch.olean" -c "$B/c/Xq_CssMatch.c" "src/Xq/CssMatch.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_CssMatch.c" -o "$B/o/Xq_CssMatch.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/CssPattern.olean" -c "$B/c/Xq_CssPattern.c" "src/Xq/CssPattern.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_CssPattern.c" -o "$B/o/Xq_CssPattern.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/CssLex.olean" -c "$B/c/Xq_CssLex.c" "src/Xq/CssLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_CssLex.c" -o "$B/o/Xq_CssLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/CssQuery.olean" -c "$B/c/Xq_CssQuery.c" "src/Xq/CssQuery.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_CssQuery.c" -o "$B/o/Xq_CssQuery.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Css.olean" -c "$B/c/Xq_Css.c" "src/Xq/Css.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Css.c" -o "$B/o/Xq_Css.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Multibyte.olean" -c "$B/c/Xq_Multibyte.c" "src/Xq/Multibyte.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Multibyte.c" -o "$B/o/Xq_Multibyte.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Charset.olean" -c "$B/c/Xq_Charset.c" "src/Xq/Charset.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Charset.c" -o "$B/o/Xq_Charset.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Codec.olean" -c "$B/c/Xq_Codec.c" "src/Xq/Codec.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Codec.c" -o "$B/o/Xq_Codec.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/CompletionData.olean" -c "$B/c/Xq_CompletionData.c" "src/Xq/CompletionData.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_CompletionData.c" -o "$B/o/Xq_CompletionData.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Cli.olean" -c "$B/c/Xq_Cli.c" "src/Xq/Cli.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Cli.c" -o "$B/o/Xq_Cli.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XNum.olean" -c "$B/c/Xq_XNum.c" "src/Xq/XNum.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XNum.c" -o "$B/o/Xq_XNum.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XRegex.olean" -c "$B/c/Xq_XRegex.c" "src/Xq/XRegex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XRegex.c" -o "$B/o/Xq_XRegex.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XValue.olean" -c "$B/c/Xq_XValue.c" "src/Xq/XValue.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XValue.c" -o "$B/o/Xq_XValue.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Xml.olean" -c "$B/c/Xq_Xml.c" "src/Xq/Xml.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Xml.c" -o "$B/o/Xq_Xml.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/HtmlLex.olean" -c "$B/c/Xq_HtmlLex.c" "src/Xq/HtmlLex.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_HtmlLex.c" -o "$B/o/Xq_HtmlLex.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/XPath.olean" -c "$B/c/Xq_XPath.c" "src/Xq/XPath.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_XPath.c" -o "$B/o/Xq_XPath.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Convert.olean" -c "$B/c/Xq_Convert.c" "src/Xq/Convert.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Convert.c" -o "$B/o/Xq_Convert.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Pager.olean" -c "$B/c/Xq_Pager.c" "src/Xq/Pager.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Pager.c" -o "$B/o/Xq_Pager.o"
"$TC/bin/lean" -R src -o "$B/lean/Xq/Main.olean" -c "$B/c/Xq_Main.c" "src/Xq/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Xq_Main.c" -o "$B/o/Xq_Main.o"
"$TC/bin/lean" -R src -o "$B/lean/Main.olean" -c "$B/c/Main.c" "src/Main.lean"
"$TC/bin/leanc" -O2 -c "$B/c/Main.c" -o "$B/o/Main.o"
cc -O2 -static -Wl,--wrap=main \
  "$B/o/Xq_Types.o" \
  "$B/o/Xq_CssDom.o" \
  "$B/o/Xq_CharMap.o" \
  "$B/o/Xq_Format.o" \
  "$B/o/Xq_Scan.o" \
  "$B/o/Xq_Json.o" \
  "$B/o/Xq_JsonFmt.o" \
  "$B/o/Xq_XCase.o" \
  "$B/o/Xq_XmlLex.o" \
  "$B/o/Xq_XmlNames.o" \
  "$B/o/Xq_XNav.o" \
  "$B/o/Xq_XParse.o" \
  "$B/o/Xq_CssMatch.o" \
  "$B/o/Xq_CssPattern.o" \
  "$B/o/Xq_CssLex.o" \
  "$B/o/Xq_CssQuery.o" \
  "$B/o/Xq_Css.o" \
  "$B/o/Xq_Multibyte.o" \
  "$B/o/Xq_Charset.o" \
  "$B/o/Xq_Codec.o" \
  "$B/o/Xq_CompletionData.o" \
  "$B/o/Xq_Cli.o" \
  "$B/o/Xq_XNum.o" \
  "$B/o/Xq_XRegex.o" \
  "$B/o/Xq_XValue.o" \
  "$B/o/Xq_Xml.o" \
  "$B/o/Xq_HtmlLex.o" \
  "$B/o/Xq_XPath.o" \
  "$B/o/Xq_Convert.o" \
  "$B/o/Xq_Pager.o" \
  "$B/o/Xq_Main.o" \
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
