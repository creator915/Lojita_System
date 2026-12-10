import LojitaCtx.Posix.Types
namespace Repeat.ShellFlags

def table : List (String × Char) :=
  [("errexit",'e'),("noglob",'f'),("ignoreeof",'I'),("interactive",'i'),("monitor",'m'),
   ("noexec",'n'),("stdin",'s'),("xtrace",'x'),("verbose",'v'),("vi",'V'),("emacs",'E'),
   ("noclobber",'C'),("allexport",'a'),("notify",'b'),("nounset",'u'),("privileged",'p'),
   ("nolog",Char.ofNat 1),("debug",Char.ofNat 2)]

private def toggle (flags : String) (ch : Char) (onOff : Bool) : String :=
  String.ofList ((table.reverse.map Prod.snd).filter (fun c => if c == ch then onOff else flags.contains c))

private def settings (flags : String) (listing : Bool) : String :=
  (if listing then "Current option settings\n" else "") ++
  String.join (table.map fun (name,c) => if listing then name ++ String.ofList (List.replicate (16-name.length) ' ') ++
      (if flags.contains c then "on\n" else "off\n")
    else (if flags.contains c then "set -o " else "set +o ") ++ name ++ "\n")

structure Result where
  flags : String
  args : List String := []
  positional : Bool := false
  command : Bool := false
  stdout : String := ""

private def bundle (shell onOff : Bool) : List Char → List String → Result → Except String (List String × Result)
  | [], args, r => .ok (args,r)
  | 'o'::cs, args, r => do
    if let name::rest := args then
      let some (_,c) := table.find? (fun kv => kv.1 == name) | throw ("Illegal option -o " ++ name)
      bundle shell onOff cs rest {r with flags := toggle r.flags c onOff}
    else bundle shell onOff cs args {r with stdout := r.stdout ++ settings r.flags onOff}
  | c::cs, args, r => do
    if table.any (fun kv => kv.2 == c) then bundle shell onOff cs args {r with flags := toggle r.flags c onOff}
    else if shell && (c == 'c' || c == 'l') then bundle shell onOff cs args {r with command := r.command || c == 'c'}
    else throw ("Illegal option -" ++ String.singleton c)

private def scan (shell : Bool) : Nat → List String → Result → Except String Result
  | 0, _, _ => .error "too many options"
  | _+1, [], r => .ok r
  | n+1, a::as, r => do
    if a == "--" then return {r with args := as,positional := true}
    if a == "-" || a == "+" then
      return {r with args := as,positional := !as.isEmpty, flags := toggle (toggle r.flags 'v' false) 'x' false}
    if !(a.startsWith "-" || a.startsWith "+") then return {r with args := a::as,positional := true}
    let (as,r) ← bundle shell (a.startsWith "-") (a.toList.drop 1) as r
    scan shell n as r

def parse (shell : Bool) (flags : String) (args : List String) : Except String Result :=
  scan shell (args.length+1) args {flags}

end Repeat.ShellFlags
