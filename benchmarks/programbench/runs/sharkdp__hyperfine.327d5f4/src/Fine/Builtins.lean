import LojitaCtx.Posix.Types
namespace Fine.Builtins

private def octal (c : Char) := '0' ≤ c && c ≤ '7'
private def dOct (c : Char) := c.toNat - '0'.toNat

-- Echo/printf escapes used by the default command interpreter. Preserve
-- unknown escapes; a backslash-c suppresses all remaining output.
private def escaped : List Char → List Char → List Char × Bool
  | [], acc => (acc.reverse,false)
  | '\\' :: 'c' :: _, acc => (acc.reverse,true)
  | '\\' :: '0' :: a :: b :: c :: cs, acc =>
    if octal a && octal b && octal c then escaped cs (Char.ofNat (((dOct a*8+dOct b)*8+dOct c)%256)::acc)
    else if octal a && octal b then escaped (c::cs) (Char.ofNat (dOct a*8+dOct b)::acc)
    else if octal a then escaped (b::c::cs) (Char.ofNat (dOct a)::acc)
    else escaped (a::b::c::cs) (Char.ofNat 0::acc)
  | '\\' :: '0' :: cs, acc =>
    let ds := (cs.take 2).takeWhile octal
    escaped (cs.drop ds.length) (Char.ofNat (ds.foldl (fun n c => n*8+dOct c) 0)::acc)
  | '\\' :: c :: cs, acc =>
    match c with
    | 'n' => escaped cs ('\n' :: acc)
    | 't' => escaped cs ('\t' :: acc)
    | 'r' => escaped cs ('\r' :: acc)
    | 'b' => escaped cs (Char.ofNat 8 :: acc)
    | 'f' => escaped cs (Char.ofNat 12 :: acc)
    | 'a' => escaped cs (Char.ofNat 7 :: acc)
    | 'v' => escaped cs (Char.ofNat 11 :: acc)
    | '\\' => escaped cs ('\\' :: acc)
    | _ => escaped cs (c :: '\\' :: acc)
  | c :: cs, acc => escaped cs (c :: acc)
termination_by cs _ => cs.length
decreasing_by all_goals simp <;> omega

def echo (args : List String) : String :=
  let (lf, vs) := match args with | "-n" :: vs => (false,vs) | _ => (true,args)
  let (chars,stop) := escaped (String.intercalate " " vs).toList []
  String.ofList chars ++ (if lf && !stop then "\n" else "")

-- Common printf formats; the less common numeric/field-width formats are
-- left to the requested standard utility rather than approximated here.
private def pass : List Char → List String → List Char → Option (List String × List Char × Bool)
  | [], args, rev => some (args,rev,false)
  | '%' :: '%' :: fs, args, rev => pass fs args ('%'::rev)
  | '%' :: spec :: fs, args, rev =>
    let val := args.headD ""
    if spec == 's' then pass fs args.tail (val.toList.reverse ++ rev)
    else if spec == 'b' then
      let (txt,halt) := escaped val.toList []
      let next := txt.reverse ++ rev
      if halt then some (args.tail,next,true) else pass fs args.tail next
    else if spec == 'd' || spec == 'i' then
      if val == "" then pass fs args.tail ('0' :: rev) else do
        let n ← val.toInt?
        if val.startsWith "0" && val.length > 1 then none
        else pass fs args.tail ((toString n).toList.reverse ++ rev)
    else none
  | ['%'], _, _ => none
  | x :: fs, args, rev => pass fs args (x :: rev)

def printf (args : List String) : Option String := do
  let fmt :: vals := args | none
  if fmt.startsWith "-" then none else
    let (cs,halt) := escaped fmt.toList []
    let mut vs := vals
    let mut rev := []
    for _ in [0:1 + vals.length] do
      let (left,out,stop) ← pass cs vs rev
      rev := out
      if stop || halt || left.isEmpty || left.length == vs.length then break
      vs := left
    return String.ofList rev.reverse

def predicate : List String → Option Bool
  | [] => some false
  | [s] => some (!s.isEmpty)
  | ["!",s] => some s.isEmpty
  | ["-n",s] => some (!s.isEmpty)
  | ["-z",s] => some s.isEmpty
  | [a,"=",b] => some (a == b)
  | [a,"!=",b] => some (a != b)
  | [a,op,b] => do
    let i ← a.toInt?
    let j ← b.toInt?
    match op with
    | "-eq" => some (i == j)
    | "-ne" => some (i != j)
    | "-lt" => some (i < j)
    | "-gt" => some (i > j)
    | "-le" => some (i ≤ j)
    | "-ge" => some (i ≥ j)
    | _ => none
  | _ => none

end Fine.Builtins
