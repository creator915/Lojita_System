import Pier.Types
namespace Pier.Display
open Pier.Types

/- Listing -/

private def selected (cfg : Config) (filters : List String) : List Script :=
  if filters.isEmpty then sorted cfg
  else (sorted cfg).flatMap fun sc =>
    let stored := sc.tags.getD []
    -- Count matches on the request side, not on the stored side.
    List.replicate (filters.countP fun t => stored.contains t) sc

-- Approximate terminal cell widths for combining marks, CJK and emoji.
-- Display width and the byte offsets for command truncation are separate.
private def charWidth (c : Char) : Nat :=
  let n := c.toNat
  if n < 0x7f then if n < 32 then 0 else 1
  else if n < 0xa0 ||
      (0x0300 ≤ n && n ≤ 0x036f) || (0x0483 ≤ n && n ≤ 0x0489) ||
      (0x0591 ≤ n && n ≤ 0x05bd) || (0x064b ≤ n && n ≤ 0x065f) ||
      (0x1ab0 ≤ n && n ≤ 0x1aff) || (0x1dc0 ≤ n && n ≤ 0x1dff) ||
      (0x200b ≤ n && n ≤ 0x200f) || (0x202a ≤ n && n ≤ 0x202e) ||
      (0x2060 ≤ n && n ≤ 0x206f) || (0x20d0 ≤ n && n ≤ 0x20ff) ||
      n == 0x3099 || n == 0x309a || (0xfe00 ≤ n && n ≤ 0xfe0f) ||
      (0xfe20 ≤ n && n ≤ 0xfe2f) || n == 0xfeff ||
      (0xe0100 ≤ n && n ≤ 0xe01ef) then 0
  else if (0x1100 ≤ n && n ≤ 0x115f) || n == 0x2329 || n == 0x232a ||
      (0x2e80 ≤ n && n ≤ 0xa4cf && n != 0x303f) ||
      (0xa960 ≤ n && n ≤ 0xa97c) || (0xac00 ≤ n && n ≤ 0xd7a3) ||
      (0xf900 ≤ n && n ≤ 0xfaff) || (0xfe10 ≤ n && n ≤ 0xfe19) ||
      (0xfe30 ≤ n && n ≤ 0xfe6f) || (0xff01 ≤ n && n ≤ 0xff60) ||
      (0xffe0 ≤ n && n ≤ 0xffe6) || (0x1b000 ≤ n && n ≤ 0x1b2ff) ||
      (0x1f300 ≤ n && n ≤ 0x1faff) || (0x20000 ≤ n && n ≤ 0x3fffd) then 2
  else 1

private def cells (s : String) : Nat :=
  -- The table does not count SGR sequences as visible text.
  let (w,_,_) := s.foldl (fun (w,esc,sgr) c =>
    if sgr then (w,false,c != 'm')
    else if esc && c == '[' then (w,false,true)
    else (w + charWidth c,c == '\x1b',false)) (0,false,false)
  w

private def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

-- A final LF terminates the last physical line rather than adding another one.
private def linesOf (s : String) : List String :=
  let ls := (s.replace "\r\n" "\n").splitOn "\n"
  if s.endsWith "\n" then ls.dropLast else ls

private abbrev Row := List (List String)

-- The preview checks a scalar count but then slices at a UTF-8 byte
-- offset. Reproduce its diagnostic without making an invalid String.
private def preview (s : String) (limit : Nat) : Except Report String := do
  if s.length ≤ limit then return s
  let mut start := 0
  let mut acc := ""
  for c in s.toList do
    if start == limit then break
    let stop := start + (String.singleton c).utf8ByteSize
    if stop > limit then
      throw (panicReport "36:52" ("byte index " ++ toString limit ++
        " is not a char boundary; it is inside '" ++ String.singleton c ++ "' (bytes " ++
        toString start ++ ".." ++ toString stop ++ ") of `" ++ s ++ "`"))
    start := stop
    acc := acc.push c
  return acc

private def makeRow (full : Bool) (limit : Nat) (sc : Script) : Except Report Row := do
  let cmd := linesOf sc.command
  let shown ← if sc.command.startsWith "#!" then pure ["#! script"]
    else if full then pure cmd else (preview (cmd.headD "") limit).map List.singleton
  return [linesOf sc.name, linesOf (String.intercalate "," (sc.tags.getD [])),
    shown, linesOf (sc.description.getD "")]

private def header : Row :=
  [["Alias"], ["Tags"], ["Command"], ["Description"]]

private def widen (widths : List Nat) (row : Row) : List Nat :=
  List.zipWith (fun w ls => ls.foldl (fun n s => max n (cells s)) w) widths row

private def paint (term : String) (isHead : Bool) (idx : Nat) (value : String) : String :=
  if term.isEmpty then value else
  let bright := term.contains "256" || term.contains "color256"
  let code := if isHead then "36" else match idx with
    | 0 => if bright then "93" else "33"
    | 1 => "32"
    | 2 => "34"
    | _ => "37"
  let off := if term.startsWith "screen" || term.startsWith "linux" ||
        term.startsWith "tmux" || term.startsWith "vt" then "\x1b[m\x0f" else "\x1b(B\x1b[m"
  if term.startsWith "vt" then value ++ off
  else if ["xterm","linux","screen","tmux","ansi","rxvt","alacritty","st"].any (term.startsWith ·)
    then "\x1b[" ++ code ++ "m" ++ value ++ off
  else value

private def renderRow (term : String) (isHead : Bool) (widths : List Nat) (row : Row) : String :=
  let height := row.foldl (fun h col => max h col.length) 1
  let ls := (widths.zip row).zipIdx.foldl (fun acc pair =>
    let ((w, col),idx) := pair
    let padded := col ++ List.replicate (height - col.length) ""
    List.zipWith (fun left s =>
      left ++ " " ++ paint term isHead idx (s ++ repeatChar ' ' (w - cells s)) ++ " ⋮") acc padded)
    (List.replicate height "⋮")
  String.join (ls.map fun s => s ++ "\n")

def render (cfg : Config) (opts : ListOpts) : Report :=
  let scripts := if opts.filterTags && opts.tags.isEmpty then [] else selected cfg opts.tags
  if opts.quiet then {out := String.join (scripts.map fun sc => sc.name ++ "\n")}
  else
    let limit := opts.width.getD (cfg.commandWidth.getD 80)
    match scripts.mapM (makeRow opts.full limit) with
    | .error e => e
    | .ok rows =>
      let widths := rows.foldl widen (widen [0, 0, 0, 0] header)
      -- Two spaces per cell and five vertical rules.
      let rule := repeatChar '≖' (widths.sum + 13) ++ "\n"
      {out := rule ++ renderRow opts.term true widths header ++ rule ++ String.join (rows.map (renderRow opts.term false widths)) ++ rule}

/- Pretty TOML -/

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 55 + n)

private def control (c : Char) : Bool :=
  c.toNat < 32 || c.toNat == 127

private def escapeBasic (acc : String) (c : Char) : String :=
  match c with
  | '"' => acc ++ "\\\""
  | '\\' => acc ++ "\\\\"
  | '\t' => acc ++ "\\t"
  | '\n' => acc ++ "\\n"
  | '\r' => acc ++ "\\r"
  | '\x08' => acc ++ "\\b"
  | '\x0c' => acc ++ "\\f"
  | _ =>
    if control c then
      ((acc ++ "\\u00").push (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))
    else acc.push c

private def basic (s : String) : String :=
  (s.foldl escapeBasic "\"").push '"'

private def key (name : String) : String :=
  if name.all (fun c => c.isAlphanum || c == '_' || c == '-') then name
  else basic name

-- Prefer literal strings. A quote at the end or a run of three would
-- collide with the closing delimiter, so use an escaped basic string.
private def value (s : String) : String :=
  if s.endsWith "'" || s.contains "'''" ||
      s.any (fun c => control c && c != '\n' && c != '\t') then
    if s.contains '\n' then
      let body := s.foldl (fun acc c => if c == '\n' then acc.push c else escapeBasic acc c) ""
      "\"\"\"\n" ++ body ++ "\"\"\""
    else basic s
  else if s.contains '\n' then "'''\n" ++ s ++ "'''"
  else if s.contains '\'' then "'''" ++ s ++ "'''"
  else "'" ++ s ++ "'"

private def tagArray : List String → String
  | [] => "[]"
  | [t] => "[" ++ value t ++ "]"
  | tags => "[\n" ++ String.join (tags.map fun t => "    " ++ value t ++ ",\n") ++ "]"

private def scriptTable (sc : Script) : String :=
  let desc := match sc.description with
    | none => ""
    | some d => "description = " ++ value d ++ "\n"
  let tags := match sc.tags with
    | none => ""
    | some ts => "tags = " ++ tagArray ts ++ "\n"
  "[scripts." ++ key sc.name ++ "]\ncommand = " ++ value sc.command ++ "\n" ++
    desc ++ tags ++ "\n"

def serialize (cfg : Config) : String :=
  let scripts := if cfg.scripts.isEmpty then "[scripts]\n\n"
    else String.join ((sorted cfg).map scriptTable)
  let width := match cfg.commandWidth with
    | none => ""
    | some n => "command_width = " ++ toString n ++ "\n"
  let interpreter := match cfg.interpreter with
    | none => ""
    | some argv => "interpreter = " ++ tagArray argv ++ "\n"
  scripts ++ "[default]\n" ++ interpreter ++ width

end Pier.Display
