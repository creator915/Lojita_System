import Tags.Types
import Tags.Registry
import Tags.Config
namespace Tags.Listings
open Tags.Types Tags.Registry Tags.Config

def pad (s : String) (width : Nat) (alignRight := false) :=
  let spaces := String.ofList (List.replicate (width-s.utf8ByteSize) ' ')
  if alignRight then spaces ++ s else s ++ spaces

def layout (c : Cfg) (hdr : Row) (rows : Rows) : String := Id.run do
  let mach := c.on "machinable"
  let withHeader := c.on "with-list-header" true
  let widths := (List.range hdr.length).map fun i =>
    (rows.foldl (fun n a => max n (col a i).utf8ByteSize) (col hdr i).length) + (if i == 0 then 1 else 0)
  let output := if col hdr 0 == "OFORMAT" then true else false
  let mut buf := ""
  for r in (if withHeader then hdr :: rows else rows) do
    let header := withHeader && r == hdr
    for i in [:hdr.length] do
      let s := (if i == 0 && header then "#" else "") ++ col r i
      if i != 0 then buf := buf.push (if mach then '\t' else ' ')
      if mach || (i+1 == hdr.length && !output) then buf := buf ++ s
      else buf := buf ++ pad s (widths[i]?.getD 0) (col hdr i == "VER" || (output && i != 0))
    buf := buf ++ (if output && !mach then " \n" else "\n")
  return buf

def mapValues (rs : Rows) (l : String) := (rs.filter (col · 0 == l)).map (col · 1)
def mapStrings (c : Cfg) (l : String) : List String :=
  let rex := (mapValues c.rexps l).map ("%" ++ · ++ "%")
  [rex, mapValues c.pats l, (mapValues c.exts l).map ("*." ++ ·)].map fun vs => String.join (vs.map (" " ++ ·))

def langName (c : Cfg) (l : String) := l ++ if c.enabled l then "" else " [disabled]"
def listKinds (c : Cfg) (l : String) (all : Bool) : String :=
  (if all then langName c l ++ "\n" else "") ++
  String.join ((c.kindOrder l).map fun r =>
    (if all then "    " else "") ++ col r 1 ++ "  " ++ col r 8 ++
    (if col r 3 == "no" then " [off]" else "") ++ "\n")

def rowsFor (c : Cfg) (key ks : String) : Rows :=
  match key with
  | "kinds-full" => c.kinds
  | "roles" => if ks == "" || ks == "*" then c.roles else c.roles.filter fun a =>
    let k := col a 1
    (tokens ks).any (selects · (left k "/") (right k "/"))
  | "pseudo-tags" => c.ptags
  | "fields" =>
    if c.fmt.endsWith "ctags" then c.fields else
      ((c.fields.filter (col · 3 == "NONE")).mergeSort (fun a b => col a 0 ≤ col b 0)) ++ c.fields.filter (col · 3 != "NONE")
  | "extras" => c.extras.map (fun a => if col a 0 == "p" then a.set 2 (yn c.withPseudo) else a)
  | "map-extensions" => c.exts
  | "map-patterns" => c.pats
  | "map-rexprs" => c.rexps
  | "aliases" => c.aliases
  | "excludes" => (c.excludes.mergeSort (· ≤ ·)).map (fun s => [s])
  | _ => entries key

def list (c : Cfg) (key lang : String) (ks := "") : String :=
  let all := lang == ""
  let langs := if all then c.langs else [lang]
  match key with
  | "languages" =>
    String.join ((c.langs.mergeSort (fun a b => a.toLower ≤ b.toLower)).map (fun l => langName c l ++ "\n"))
  | "maps" => String.join (langs.map (fun l => pad l 8 ++ String.join (mapStrings c l) ++ "\n"))
  | "kinds" => String.join (langs.map (listKinds c · all))
  | _ =>
    let hdr := (table key).headD []
    let rows := rowsFor c key ks
    let i := if ["fields","extras"].contains key then 3 else if key == "subparsers" then 1 else 0
    let skip := if all || i != 0 then 0 else 1
    let rs := if all then rows else rows.filter (col · i == lang)
    let rs := if !all && key == "kinds-full" then rs.mergeSort (fun a b => col a 1 ≤ col b 1) else rs
    layout c (hdr.drop skip) (rs.map (·.drop skip))

def describe (c : Cfg) (l : String) : String := Id.run do
  let mut s := "About " ++ l ++ " language\n=======================================================\nenabled: " ++
    yn (c.enabled l) ++ "\nversion: " ++ langVersion l ++ "\n"
  let sep := "\n-------------------------------------------------------\n"
  for (key,val) in ["rexprs","patterns","extensions"].zip (mapStrings c l) do
    s := s ++ "\nMappings/" ++ key ++ sep ++ val ++ "\n"
  for (key,name) in [("aliases","Aliases"),("kinds-full","Kinds"),("roles","Roles"),("fields","Fields"),
      ("extras","Extras"),("params","Parameters"),("subparsers","Sub parsers stacked on this parser")] do
    s := s ++ "\n" ++ name ++ sep ++ list c key l
  return s ++ "\nImplementation specific status" ++ sep ++ "allow null tags: " ++ yn (l == "JSON") ++ "\n"

abbrev Result := UInt32 × String × String

def run (c : Cfg) : Result := Id.run do
  let fail := fun (m : String) => ((1 : UInt32), "", (c.die m).err)
  if c.fail then return (1,"",c.err)
  let v := c.arg
  let ok := fun (s : String) => ((0 : UInt32),s,c.err)
  match c.act with
  | "help" | "help-full" => return ok (helpText (c.act == "help-full"))
  | "license" => return ok license
  | "_force-quit" => return (UInt32.ofNat (v.toNat?.getD 0),"",c.err)
  | "version" =>
    if v == "" then return ok version
    if v == "NONE" then return ok "ctags: 6.2.0\nrepoinfo: 1cdb801\noutput: 1.1\n"
    let l := c.lang v
    if l == "" then return fail (unknownLang v c.act false)
    return ok ("parser/" ++ v ++ ": " ++ langVersion l ++ "\n")
  | "describe-language" =>
    if v == "" then return fail "No language given in \"--describe-language\" option"
    let l := c.lang v
    if l == "" then return fail (unknownLang ("--" ++ v) c.act false)
    return ok (describe c l)
  | _ =>
    let key := right c.act "-"
    let v := if ["kinds","kinds-full","maps","roles","fields","extras","map-extensions","map-rexprs","map-patterns","params","aliases","subparsers"].contains key then v else ""
    let l := left v "."
    let all := l == "" || l.toLower == "all"
    let lang := if all then "" else if l.toLower == "none" && ["fields","extras"].contains key then "NONE" else c.lang l
    if lang == "" && !all then return fail (unknownLang l c.act (!["roles","subparsers"].contains key))
    return ok (list c key lang (right v "."))

end Tags.Listings
