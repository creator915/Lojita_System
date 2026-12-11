import Nom.Files
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Nom.Terminfo
open Nom.Files LojitaCtx.Posix

structure Style where
  cyan : String := ""
  magenta : String := ""
  reset : String := ""

private def word (bs : ByteArray) (i : Nat) : Nat :=
  (bs[i]?.getD 0).toNat + (bs[i+1]?.getD 0).toNat * 256

private def field (bs : ByteArray) (count offsets data : Nat) (idx : Nat) : String :=
  if idx >= count then "" else
    let off := word bs (offsets + 2*idx)
    if off >= 65534 then "" else
      str ((bs.extract (data+off) bs.size).data.toList.takeWhile (· != 0))

private def noDelay (cs : List Char) := remove cs false
where
  remove : List Char → Bool → List Char
    | [], _ => []
    | '$' :: '<' :: more, false => remove more true
    | c :: more, true => remove more (c != '>')
    | c :: more, false => c :: remove more false

private structure Expansion where
  stack : List Nat := []
  output : String := ""
  enabled : Bool := true
  branch : List (Bool × Bool) := []
  param : Nat

private def cond (v : Bool) : Nat := if v then 1 else 0

private def binary (c : Char) (l r : Nat) : Nat :=
  match c with
  | '=' => cond (l == r) | '<' => cond (l < r) | '>' => cond (l > r)
  | '+' => l+r | '-' => l-r | '*' => l*r | '/' => l/r | 'm' => l%r
  | '&' => l &&& r | '^' => l ^^^ r | '|' => l ||| r
  | 'A' => cond (l != 0 && r != 0) | 'O' => cond (l != 0 || r != 0)
  | _ => 0

-- Interpret the numeric parameter and conditional stack of set_a_foreground.
private def expand (s : Expansion) : List Char → String
  | [] => s.output
  | '%' :: 'p' :: n :: cs =>
    expand (if s.enabled then {s with stack := (if n == '1' then s.param else 0) :: s.stack} else s) cs
  | '%' :: '{' :: cs =>
    let ns := cs.takeWhile (· != '}')
    let n := (String.ofList ns).toNat?.getD 0
    expand (if s.enabled then {s with stack := n :: s.stack} else s) (cs.drop (ns.length+1))
  | '%' :: '?' :: cs => expand {s with branch := (s.enabled,false)::s.branch} cs
  | '%' :: 't' :: cs =>
    let (parent,taken) := s.branch.head?.getD (s.enabled,false)
    let b := s.enabled && s.stack.head?.getD 0 != 0
    expand {s with enabled := b, branch := (parent,taken || b)::s.branch.tail,
                   stack := if s.enabled then s.stack.tail else s.stack} cs
  | '%' :: 'e' :: cs =>
    let (parent,taken) := s.branch.head?.getD (s.enabled,false)
    expand {s with enabled := parent && !taken} cs
  | '%' :: ';' :: cs =>
    expand {s with enabled := (s.branch.head?.getD (true,false)).1, branch := s.branch.tail} cs
  | '%' :: key :: cs =>
    if !s.enabled then expand s cs
    else if key == 'd' then expand {s with output := s.output ++ toString (s.stack.head?.getD 0), stack := s.stack.tail} cs
    else if key == 'c' then expand {s with output := s.output.push (Char.ofNat (s.stack.head?.getD 0)), stack := s.stack.tail} cs
    else if key == 'i' then expand {s with param := s.param+1} cs
    else if key == '%' then expand {s with output := s.output.push '%'} cs
    else if "=<>+-*/m|&^AO".contains key then
      let v := binary key (s.stack[1]?.getD 0) (s.stack.head?.getD 0)
      expand {s with stack := v :: s.stack.drop 2} cs
    else expand s cs
  | c :: cs => expand (if s.enabled then {s with output := s.output.push c} else s) cs
termination_by cs => cs.length
decreasing_by all_goals simp <;> omega

private def decode (bs : ByteArray) : Style := Id.run do
  let magic := word bs 0
  if magic != 0x11a && magic != 0x21e then return {}
  let capEnd := 12 + word bs 2 + word bs 4
  let numOff := capEnd + capEnd%2
  let numSize := if magic == 0x21e then 4 else 2
  let offsets := numOff + numSize*(word bs 6)
  let count := word bs 8
  let data := offsets + count*2
  let get := fun i => noDelay ((field bs count offsets data i).toList)
  let color := fun n => expand {param := n} (get 359)
  return {cyan := color 6, magenta := color 5, reset := String.ofList (get 39)}

private def loadFile (path : String) : Call (Option ByteArray) := do
  let p := bytes path
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs | return none
  if st.kind != .regular || st.size > 524288 then return none
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none p {nonblock := true, cloexec := true} 0)).toSys hFs | return none
  let data ← FreeSys.call (PolyOp.observe (.stream fd st.size none)).toSys hIo
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return (toResult data).toOption

private def firstFound (fallback : Style) : List String → Call Style
  | [] => pure fallback
  | p :: ps => do
    match ← loadFile p with
    | some bs => return decode bs
    | none => firstFound fallback ps

def style (term : String) (db home dirs : String) : Call Style :=
  if term.isEmpty || term.contains '/' || term.startsWith "." || term == "dumb" then pure {}
  else
    let letter := String.ofList (term.toList.take 1)
    let c := term.toList.head?.getD 'x'
    let hex := String.ofList [(c.toNat/16).digitChar, (c.toNat%16).digitChar]
    let roots := [db, if home.isEmpty then "" else home ++ "/.terminfo"] ++ dirs.splitOn ":" ++
         ["/etc/terminfo","/lib/terminfo","/usr/share/terminfo","/usr/share/misc/terminfo"]
    let ansi := ["xterm","screen","tmux","rxvt","linux","konsole","ansi","eterm","iterm","cygwin"].any (fun s => term.startsWith s)
    let fallback : Style := if ansi then ⟨"\x1b[36m", "\x1b[35m", "\x1b[0m"⟩ else {}
    firstFound fallback <| (roots.filter (!·.isEmpty)).flatMap (fun d => [d++"/"++letter++"/"++term,d++"/"++hex++"/"++term])

end Nom.Terminfo
