import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Syscall
import Diffr.Types
import Diffr.Main
import Diffr.Tokens
namespace Diffr.Checks
open LojitaCtx.Posix Diffr.Types

-- Exercise short writes, a read interrupted in the middle of a physical
-- line, split UTF-8 and escape sequences, and an un-terminated final line.
private structure Sim where
  fragments : List Bytes
  interrupted : Bool := false
  out : Bytes := []
  err : Bytes := []

private def run : Nat → Prefix CoreCaps UInt32 → Sim → Option (Bytes × Bytes × UInt32)
  | 0, _, _ => none
  | n+1, p, st =>
    match p with
    | .done code => some (st.out, st.err, code)
    | .suspended => none
    | .ask .getArgs _ reply => run n (reply (.ok [b "--line-numbers", b "aligned"])) st
    | .ask (.read _ _) _ reply =>
      if st.interrupted then
        run n (reply (.ok ((st.fragments.headD []).toByteArray))) {st with fragments := st.fragments.drop 1, interrupted := false}
      else run n (reply (.err .EINTR)) {st with interrupted := true}
    | .ask (.write fd buf) _ reply =>
      let sz := min 3 buf.size
      let xs := (buf.extract 0 sz).data.toList
      let st := if fd == 1 then {st with out := st.out ++ xs} else {st with err := st.err ++ xs}
      run n (reply (.ok sz)) st
    | .ask _ _ _ => none

def fragmented : Bool :=
  let input := b "@@ -7 +17 @@\n-\x1b[31m  café+foo\x1b[m\n+   café-bar"
  let expected := b "\x1b[0m@@ -7 +17 @@\x1b[0m\n\x1b[0m\x1b[31m 7   \x1b[0m\t\x1b[0m\x1b[31m-  \x1b[0m\x1b[0m\x1b[31mcafé\x1b[0m\x1b[0m\x1b[1m\x1b[38;2;255;255;255m\x1b[41m+foo\x1b[0m\n\x1b[0m\x1b[32m   17\x1b[0m\t\x1b[0m\x1b[32m+   \x1b[0m\x1b[0m\x1b[32mcafé\x1b[0m\x1b[0m\x1b[1m\x1b[38;2;255;255;255m\x1b[42m-bar\x1b[0m"
  let inp := input.map (fun x => [x])
  run 512 (Diffr.Main.app.observe 512) {fragments := inp} == some (expected, [], 0)

def numberingFailure : Bool :=
  let input := b "@bad\n context\n-x\n+y\n"
  run 512 (Diffr.Main.app.observe 512) {fragments := [input]} ==
    some (b "\x1b[0m@bad\x1b[0m\n  0\x1b[0m context\x1b[0m\n", b "io error: failed to write whole buffer\n", 255)

def bytePreserving : Bool := Id.run do
  for bad in [[255], [0xe1,0x80], [0xf0,0x80], [0xed,0xa0,0x80], [0xc1], [0x80,0x80]] do
    let xs := b "one ά猫." ++ bad ++ b "👩‍💻  \tβ\r\n"
    if (Tokens.tokenize xs).flatten != xs then return false
  return true

def summary : Bool := fragmented && numberingFailure && bytePreserving

end Diffr.Checks
