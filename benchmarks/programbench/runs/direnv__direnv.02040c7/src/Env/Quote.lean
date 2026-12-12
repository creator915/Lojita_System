import Std.Data.HashMap.Basic
namespace Env.Quote

private def digit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexByte (out : String) (n : Nat) : String :=
  (out.push (digit (n / 16))).push (digit (n % 16))

private def control : Nat → Option Char
  | 7 => some 'a'
  | 8 => some 'b'
  | 9 => some 't'
  | 10 => some 'n'
  | 11 => some 'v'
  | 12 => some 'f'
  | 13 => some 'r'
  | _ => none

private inductive Style where
  | bash | fish | tcsh

-- Escape octets rather than code points, including each byte of non-ASCII UTF-8.
private def appendByte (style : Style) (out : String) (b : UInt8) : String :=
  let n := b.toNat
  if n < 32 || n >= 127 then
    let code := control n
    match style with
    | .fish =>
      match code with
      | some c => ((out ++ "'\\").push c).push '\''
      | none => (hexByte (out ++ "'\\X") n).push '\''
    | _ =>
      match code with
      | some c => (out.push '\\').push c
      | none => hexByte (out ++ "\\x") n
  else
    let c := Char.ofNat n
    if c == '\'' || c == '\\' then (out.push '\\').push c
    else match style with
      | .tcsh =>
        if c == ' ' then (out.push '\\').push c
        else if "\"#!%+:=$&()*;<>?[{|}~".contains c then ((out.push '"').push c).push '"'
        else out.push c
      | _ => out.push c

private def quoteBytes (style : Style) (s : String) : String :=
  if s.isEmpty then "''" else
  let start := match style with
    | .bash => "$'"
    | .fish => "'"
    | .tcsh => ""
  let body := s.toUTF8.data.foldl (appendByte style) start
  match style with
  | .tcsh => body
  | _ => body.push '\''

def bashWord (s : String) : String :=
  if s != "" && s.toList.all (fun c => c.isUpper || c.isDigit || "_.,-/@".contains c) then s
  else quoteBytes .bash s

private def bash (key : String) : Option String → String
  | none => "unset " ++ key ++ ";"
  | some v => "export " ++ bashWord key ++ "=" ++ bashWord v ++ ";"

private def fish (key : String) : Option String → String
  | none =>  "set -e -g " ++ quoteBytes .fish key ++ ";"
  | some v =>
    if key == "PATH" then
      "set -x -g PATH " ++ String.intercalate " " ((v.splitOn ":").map (quoteBytes .fish)) ++ ";"
    else "set -x -g " ++ quoteBytes .fish key ++ " " ++ quoteBytes .fish v ++ ";"

private def tcsh (key : String) : Option String → String
  | none => "unsetenv " ++ key ++ " ;"
  | some v =>
    if key == "PATH" then
      "set path = ( " ++ String.intercalate " " ((v.splitOn ":").map (quoteBytes .tcsh)) ++ " );"
    else "setenv " ++ key ++ " " ++ quoteBytes .tcsh v ++ " ;"

private def single (s : String) : String :=
  "'" ++ s.replace "'" "''" ++ "'"

private def pwsh (key : String) (v : Option String) : String :=
  let name := ((key.replace "`" "``").replace "}" "`}").replace "{" "`{"
  match v with
  | some x => "${env:" ++ name ++ "}=" ++ single x ++ ";"
  | none => "Remove-Item -LiteralPath " ++ single ("env:/" ++ key) ++ ";"

private def vimString (s : String) : String :=
  single ((s.replace "\n" "\\n").replace "\r" "\\r")

private def vim (key : String) (v : Option String) : String :=
  "call setenv(" ++ vimString key ++ "," ++ (v.map vimString).getD "v:null" ++ ")\n"

private def systemdValue (s : String) : String :=
  if s.toList.any (fun c => " \t\r\n'\"\\".contains c) then
    "\"" ++ s.replace "\"" "\\\"" ++ "\""
  else s

private def systemd (key : String) (v : Option String) : String :=
  match v with
  | some x => key ++ "=" ++ systemdValue x ++ "\n"
  | none => ""

/-- Render updates in input order, excluding the extra newline from dotenv's println. -/
def render (shell : String) (vars : List (String × Option String)) : String :=
  let emit := match shell with
    | "bash" | "zsh" => bash
    | "fish" => fish
    | "tcsh" => tcsh
    | "pwsh" => pwsh
    | "vim" => vim
    | "systemd" => systemd
    | _ => fun _ _ => ""
  vars.foldl (fun out kv => out ++ emit kv.1 kv.2) ""

end Env.Quote
