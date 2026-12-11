import Ws.Core
namespace Ws.Cli
open Ws.Core

def usage : String :=
  "Usage: /workspace/executable [options] myservice.wsdl\n" ++
  "  -d string\n    \tDirectory under which package directory will be created (default \"./\")\n" ++
  "  -i\tSkips TLS Verification\n" ++
  "  -make-public\n    \tMake the generated types public/exported (default true)\n" ++
  "  -o string\n    \tFile where the generated code will be saved (default \"myservice.go\")\n" ++
  "  -p string\n    \tPackage under which code will be generated (default \"myservice\")\n" ++
  "  -v\tShows gowsdl version\n"

private def boolValue (s : String) : Option Bool :=
  if ["1", "t", "T", "TRUE", "true", "True"].contains s then some true
  else if ["0", "f", "F", "FALSE", "false", "False"].contains s then some false
  else none

private def hexByte (n : Nat) : String :=
  let digit := fun i => Char.ofNat (if i < 10 then 48 + i else 87 + i)
  String.ofList [digit (n / 16), digit (n % 16)]

private def escape (c : Char) : String :=
  match c.toNat with
  | 7 => "\\a"
  | 8 => "\\b"
  | 9 => "\\t"
  | 10 => "\\n"
  | 11 => "\\v"
  | 12 => "\\f"
  | 13 => "\\r"
  | 34 => "\\\""
  | 92 => "\\\\"
  | n =>
    if n < 32 || n == 127 then "\\x" ++ hexByte n
    else if n > 127 && n ≤ 160 || n == 173 || n == 65279 ||
            (8192 ≤ n && n ≤ 8207) || (8232 ≤ n && n ≤ 8239) then
      "\\u" ++ hexByte (n / 256) ++ hexByte (n % 256)
    else String.singleton c

private abbrev Result := Except (UInt32 × String × String) (Options × String)

private def bad (msg : String) : Result :=
  .error (2, "", msg ++ "\n" ++ usage)

private def setString (o : Options) (key val : String) : Options :=
  match key with
  | "p" => {o with pkg := val}
  | "d" => {o with dir := val}
  | _ => {o with out := val}

-- The filename is taken before parsing, even if consumed as a flag or its value.
private def flags (file : String) (o : Options) (args : List String) : Result :=
  let finish : Result := if o.version then .error (0, "🍀  v0.5.0\n", "") else .ok (o, file)
  match args with
  | [] => finish
  | arg :: rest =>
    if !arg.startsWith "-" || arg == "-" || arg == "--" then finish
    else
      let raw := (arg.drop (if arg.startsWith "--" then 2 else 1)).toString
      if raw.startsWith "-" || raw.startsWith "=" then bad ("bad flag syntax: " ++ arg)
      else
        let parts := raw.splitOn "="
        let key := parts.headD ""
        let val := String.intercalate "=" parts.tail
        let bare := parts.tail.isEmpty
        match key with
        | "h" | "help" => .error (0, "", usage)
        | "p" | "o" | "d" =>
          if bare then
            match rest with
            | [] => bad ("flag needs an argument: -" ++ key)
            | x :: xs => flags file (setString o key x) xs
          else flags file (setString o key val) rest
        | "v" | "i" | "make-public" =>
          match boolValue (if bare then "true" else val) with
          | none => bad ("invalid boolean value \"" ++ String.join (val.toList.map escape) ++
                         "\" for -" ++ key ++ ": parse error")
          | some b =>
            let next := match key with
              | "v" => {o with version := b}
              | "i" => {o with skipTLS := b}
              | _ => {o with exportTypes := b}
            flags file next rest
        | _ => bad ("flag provided but not defined: -" ++ key)

def parse (args : List String) : Except (UInt32 × String × String) (Options × String) :=
  match args.getLast? with
  | none => .error (0, "", usage)
  | some file => flags file {} args

def clean (path : String) : String :=
  let root := path.startsWith "/"
  let stack := (path.splitOn "/").foldl (fun (acc : List String) part =>
    if part == "" || part == "." then acc
    else if part != ".." then part :: acc
    else match acc with
      | name :: rest => if name == ".." then part :: acc else rest
      | [] => if root then [] else [".."]) []
  let body := String.intercalate "/" stack.reverse
  if root then "/" ++ body else if body.isEmpty then "." else body

def join (paths : List String) : String :=
  match paths.dropWhile String.isEmpty with
  | [] => ""
  | ps => clean (String.intercalate "/" ps)

end Ws.Cli
