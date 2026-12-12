import Tags.Types
import Tags.Registry
namespace Tags.Config
open Tags.Types Tags.Registry

def yes (s : String) : Bool := ["","on","yes","1","true"].contains s.toLower
def noVal (s : String) : Bool := ["no","false","off","0"].contains s.toLower
def yn (b : Bool) := if b then "yes" else "no"
def signed (s : String) := s.startsWith "+" || s.startsWith "-"
def unsign (s : String) := if signed s then drop s 1 else s

structure Cfg where
  opts : List (String × String) := []
  files : List String := []
  err : String := ""
  fail : Bool := false
  act : String := ""
  arg : String := ""
  langs : List String := languages
  disabled : List String := ["Unknown","Cargo","TOML"]
  kinds : Rows := entries "kinds-full"
  fields : Rows := entries "fields"
  extras : Rows := entries "extras"
  roles : Rows := entries "roles"
  ptags : Rows := entries "pseudo-tags"
  exts : Rows := entries "map-extensions"
  pats : Rows := entries "map-patterns"
  rexps : Rows := entries "map-rexprs"
  aliases : Rows := entries "aliases"
  excludes : List String := (entries "excludes").map (col · 0)
  exceptions : List String := []
  fmt : String := "u-ctags"
  sort : Nat := 1
  excmd : String := "mixed"
  force : String := ""
  pseudo : Option Bool := none
  early : Bool := true
  deriving Inhabited

def Cfg.opt (c : Cfg) (key : String) (d := "") := (c.opts.reverse.lookup key).getD d
def Cfg.on (c : Cfg) (key : String) (d := false) := yes (c.opt key (yn d))
def Cfg.has (c : Cfg) (key : String) := c.opts.any (·.1 == key)
def Cfg.values (c : Cfg) (key : String) := c.opts.filterMap (fun p => if p.1 == key then some p.2 else none)
def Cfg.output (c : Cfg) : String :=
  if c.on "filter" then "-" else
  c.opt "output" (match c.fmt with | "json" | "xref" => "-" | "etags" => "TAGS" | _ => "tags")
def Cfg.stdout (c : Cfg) := ["-","/dev/stdout"].contains c.output
def Cfg.withPseudo (c : Cfg) := c.pseudo.getD (!c.stdout && c.fmt != "etags")
def Cfg.lang (c : Cfg) (l : String) := (c.langs.find? (·.toLower == l.toLower)).getD ""
def Cfg.enabled (c : Cfg) (l : String) := !c.disabled.contains l
def Cfg.msg (c : Cfg) (m : String) := {c with err := c.err ++ "executable: " ++ m ++ "\n"}
def Cfg.warn (c : Cfg) (m : String) := {c.msg ("Warning: " ++ m) with fail := c.on "_fatal-warnings"}
def Cfg.die (c : Cfg) (m : String) := {c.msg m with fail := true}
def Cfg.record (c : Cfg) (k v : String) := { c with opts := c.opts ++ [(k,v)] }
def Cfg.stopped (c : Cfg) := c.fail || c.act != ""
def Cfg.feature (c : Cfg) (k : String) :=
  c.extras.any fun r => col r 3 == "NONE" && (col r 0 == k || col r 1 == k) && col r 2 == "yes"
def Cfg.field (c : Cfg) (k : String) (l := "NONE") :=
  c.fields.any fun r => col r 3 == l && (col r 0 == k || col r 1 == k) && col r 2 == "yes"
def Cfg.kindRows (c : Cfg) (l : String) := c.kinds.filter (col · 0 == l)
def Cfg.roleOn (c : Cfg) (l letter role : String) :=
  !c.roles.any fun r => col r 0 == l && left (col r 1) "/" == letter && col r 2 == role && col r 3 == "off"
def Cfg.kindOrder (c : Cfg) (l : String) : Rows :=
  let rs := c.kindRows l
  let order := col ((parsers.find? (col · 0 == l)).getD []) 1
  let pos := fun a => if l == "RpmSpec" && col a 2 == "patch" then 4 else order.toList.idxOf ((col a 1).toList.headD ' ')
  rs.mergeSort fun a b => pos a ≤ pos b
def langVersion (l : String) := ((parsers.find? (col · 0 == l)).getD [])[2]?.getD "0.0"

def letters (s : String) : List String := s.toList.map String.singleton

-- Both signs and long names in braces can occur anywhere in a selector.
def tokens (s : String) : List String := Id.run do
  let mut out := #[]
  let mut word := ""
  for x in s.toList do
    if x == '{' || word != "" then
      word := word.push x
      if x == '}' then
        out := out.push word
        word := ""
    else out := out.push (String.singleton x)
  return out.toList

def longName (k : String) := take (drop k 1) (k.length-2)
def selects (k short long : String) := k == "*" || k == short || k == "{" ++ long ++ "}"

def toggle (v short long : String) (prev : Bool) : Bool := Id.run do
  let mut b := signed v && prev
  let mut add := true
  for k in tokens v do
    if k == "-" then add := false
    else if k == "+" then add := true
    else if selects k short long then b := add
  return b

def unknownLang (v k : String) (opt := true) :=
  "Unknown language \"" ++ v ++ "\" in \"" ++ k ++ "\"" ++ (if opt then " option" else "")

def setLanguage (c : Cfg) (v : String) : Cfg := Id.run do
  let mut r := if signed v then c else { c with disabled := c.langs }
  let mut add := true
  let mut cargo := !signed v
  let mut toml := cargo
  for t in v.splitOn "," do
    if t.isEmpty then continue
    if signed t then add := t.startsWith "+"
    let l := unsign t
    if l.toLower == "all" then
      r := {r with disabled := if add then [] else r.langs}
      cargo := true
      toml := true
    else
      let name := r.lang l
      if name == "" then continue
      if name == "Cargo" then cargo := true
      if name == "TOML" then toml := true
      r := {r with disabled := if add then r.disabled.erase name else r.disabled.insert name}
  if cargo then
    r := r.warn "Enabling Cargo subparser may enable TOML parser."
  if toml then r := r.warn "The current implementation of the TOML parser is broken."
  for t in v.splitOn "," do
    let l := unsign t
    if l != "" && l.toLower != "all" && c.lang l == "" then r := r.warn (unknownLang l "languages")
  return r

def setKinds (c : Cfg) (k l v : String) : Cfg := Id.run do
  let all := l.toLower == "all"
  let lang := c.lang l
  if !all && lang == "" then return c.warn (unknownLang l k)
  let mut r := c
  for tok in tokens v do
    if ["+","-","*","F","{file}"].contains tok then continue
    if all then return c.die "only '*', 'F', \"{file}\" or their combination is acceptable as kind letter for --kinds-all"
    if !(c.kindRows lang).any (fun a => selects tok (col a 1) (col a 2)) then
      let name := if tok.startsWith "{" then longName tok else tok
      r := r.warn ("Unsupported kind: '" ++ name ++ "' for --" ++ k ++ " option")
  let rs := c.kinds.map fun a =>
    if all || col a 0 == lang || (["C","C++","CUDA"].contains lang && col a 6 == "C" && (lang == "C" || (c.kindRows lang).any (col · 1 == col a 1))) then
      a.set 3 (yn (toggle v (col a 1) (col a 2) (col a 3 == "yes")))
    else a
  return {r with kinds := rs}

def setFlags (c : Cfg) (k v : String) : Cfg := Id.run do
  let ext := k.startsWith "extra"
  let l := right k "-"
  let lang := if l == "" then "NONE" else c.lang l
  let all := l.toLower == "all"
  if !all && lang == "" then return c.warn ("Unknown language: " ++ l ++ " (ignoring \"--" ++ k ++ "\")")
  let use := fun (a : Row) => if all then col a 3 != "NONE" else col a 3 == lang
  let rows := if ext then c.extras else c.fields
  let mut r := c
  for t in tokens v do
    if ["+","-","*"].contains t then continue
    if l != "" && !ext && !t.startsWith "{" then return c.die ("only long name can be used in per language field spec: '" ++ t ++ "'")
    if !(rows.any fun a => use a && selects t (col a 0) (col a 1)) then
      if t.startsWith "{" && !ext then return r.die ("no such field: '" ++ longName t ++ "'")
      r := r.warn ("Unsupported parameter '" ++ t ++ "' for \"" ++ k ++ "\" option")
    else if !ext && c.fmt.endsWith "ctags" && ["N","F","P"].contains t && v.contains ("-" ++ t) then
      let name := col ((rows.find? (col · 0 == t)).getD []) 1
      r := r.warn ("Cannot disable fixed field: '" ++ t ++ "'{" ++ name ++ "} in ctags output mode")
  let rs := rows.map fun a =>
    if use a then
      let fixed := !ext && c.fmt.endsWith "ctags" && col a 5 == "yes"
      a.set 2 (yn (fixed || toggle v (col a 0) (col a 1) (col a 2 == "yes")))
    else a
  if !ext then return {r with fields := rs}
  let explicit := l == "" && (!signed v || (tokens v).any (selects · "p" "pseudo"))
  return {r with extras := rs, pseudo := if explicit then some (toggle v "p" "pseudo" (c.feature "p")) else c.pseudo}

def setPtags (c : Cfg) (v : String) : Cfg :=
  let name := unsign v
  if name != "" && name != "*" && !c.ptags.any (col · 0 == name) then c.die ("Unknown pseudo tag name: " ++ name)
  else
    {c with ptags := c.ptags.map fun a =>
      if name == "*" || col a 0 == name then a.set 1 (if v.startsWith "-" then "off" else "on")
      else if signed v then a else a.set 1 "off"}

def mapChange (c : Cfg) (l v : String) (exclusive := false) : Cfg := Id.run do
  let lang := c.lang l
  let val := unsign v
  let reset := !signed v
  let mut r := c
  if reset then
    let f := fun a => col a 0 != lang
    r := {c with exts := c.exts.filter f, pats := c.pats.filter f, rexps := c.rexps.filter f}
  if val == "" then return r
  if val == "default" then
    let orig := fun key => (entries key).filter (col · 0 == lang)
    return {r with exts := r.exts ++ orig "map-extensions", pats := r.pats ++ orig "map-patterns", rexps := r.rexps ++ orig "map-rexprs"}
  let pat := val.startsWith "(" && val.endsWith ")"
  let rex := val.startsWith "%"
  if !pat && !rex && !val.startsWith "." then return c.die ("Badly formed language map for " ++ lang ++ " language")
  let vals := if pat || rex then [longName val] else if exclusive then (drop val 1).splitOn "." else [left (drop val 1) "."]
  for x in vals do
    let row := [lang,x] ++ (if rex then ["sensitive"] else [])
    let change := fun (rs : Rows) =>
      if v.startsWith "-" then rs.erase row else
      (if exclusive then rs.filter (col · 1 != x) else rs) ++ [row]
    if pat then r := {r with pats := change r.pats}
    else if rex then r := {r with rexps := change r.rexps}
    else r := {r with exts := change r.exts}
  return r

def defKind (c : Cfg) (key lang v : String) (regex : Bool) : Cfg := Id.run do
  let parts := v.splitOn ","
  if !regex then
    if parts.length < 2 || (col parts 0).length != 1 then return c.die ("wrong kind definition in \"--" ++ key ++ "\" option: no comma after letter")
    if col parts 0 == "F" then return c.die ("the kind letter `F' in \"--" ++ key ++ "\" option is reserved for \"file\" kind")
    if parts.length < 3 then return c.die ("no kind description specified in \"--" ++ key ++ "\" option")
  let letter := if col parts 0 == "" then "r" else col parts 0
  if (c.kindRows lang).any (col · 1 == letter) then
    if regex then return c
    return c.warn ("the kind for letter `" ++ letter ++ "' specified in \"--" ++ key ++ "\" option is already defined.")
  let name := parts[1]?.getD "regex"
  let desc := if parts.length > 2 then String.intercalate "," (parts.drop 2) else name
  return {c with kinds := c.kinds ++ [[lang,letter,name,"yes","no","0","NONE","0",desc]]}

def booleanOpts := words "filter links recurse append guess-language-eagerly put-field-prefix if0 line-directives machinable with-list-header quiet verbose _fatal-warnings _force-initializing"
def regularOpts := words "output L h I D filter-terminator etags-include output-encoding input-encoding optlib-dir _xformat _anonhash _interactive _dump-options _dump-keywords _dump-prelude"
def langOpts := words "alias map kinddef regex mline-regex input-encoding param roles _fielddef _extradef _roledef _scopesep _pretend _prelude _sequel _paramdef _mtable-regex _tabledef _mtable-extend"
def actions := words "help help-full version license describe-language _force-quit"
def isListing (k : String) :=
  (k.startsWith "list-" || k.startsWith "_list-") &&
  (tables.any (·.1 == right k "-") || ["languages","maps","kinds"].contains (right k "-"))

def setRole (c : Cfg) (l ks v : String) : Cfg :=
  {c with roles := c.roles.map fun a =>
    let name := col a 1
    let matchK := ks == "*" || (tokens ks).any (selects · (left name "/") (right name "/"))
    if (col a 0 == l || l == "all") && matchK then
      a.set 3 (if toggle v "" (col a 2) (col a 3 == "on") then "on" else "off")
    else a}

def langOption (c : Cfg) (k base v : String) : Cfg := Id.run do
  let t := drop k (base.length+1)
  let l := left t "."
  let lang := c.lang l
  if base == "roles" && unsign v != "" && !(unsign v).startsWith "{" && unsign v != "*" then
    return c.die ("unexpected character " ++ take (unsign v) 1 ++ " in --" ++ k ++ "=" ++ v ++ " option")
  if base == "roles" && l == "all" then return setRole c l (right t ".") v
  if lang == "" then return c.die (unknownLang l k)
  match base with
  | "param" =>
    let key := right t "."
    if !(entries "params").any (fun a => col a 0 == lang && col a 1 == key) then return c.die ("no such parameter in " ++ lang ++ ": " ++ key)
    return c
  | "map" => return mapChange c lang v
  | "alias" =>
    let rs := if signed v then c.aliases else c.aliases.filter (col · 0 != lang)
    let row := [lang,unsign v]
    let add := if v == "" then [] else if v == "default" then (entries "aliases").filter (col · 0 == lang) else [row]
    return {c with aliases := if v.startsWith "-" then rs.erase row else rs ++ add}
  | "kinddef" => return defKind c k lang v false
  | "regex" | "mline-regex" =>
    if v.isEmpty || v.startsWith "@" then return c
    let sep := take v 1
    let parts := (v.replace ("\\" ++ sep) " ").splitOn sep
    if parts.length == 3 then return c.warn (col parts 1 ++ ": regexp missing final separator")
    if parts.length < 4 then return c.warn (drop v 1 ++ ": incomplete regexp")
    if v.contains "{placeholder}" then return c
    return defKind c k lang (if parts.length < 5 then "" else col parts 3) true
  | "roles" => return setRole c lang (right t ".") v
  | "_fielddef" =>
    return {c with fields := c.fields ++ [["-",left v ",","no",lang,"s--","no","--","0",right v ","]]}
  | "_extradef" =>
    return {c with extras := c.extras ++ [["-",left v ",","no",lang,"no","0",right v ","]]}
  | _ => return c

def option (prev : Cfg) (k v : String) (short := false) : Cfg := Id.run do
  let c := {prev.record k v with early := prev.early && ["options","quiet","verbose"].contains k}
  let invalid := "Invalid value for \"" ++ k ++ "\" option"
  let after := !c.files.isEmpty
  if after && ["sort","output-format","append","filter","format","output"].contains k then
    return c.die ("--" ++ k ++ " option may not follow a file name")
  if actions.contains k || isListing k then return {c with act := k, arg := v}
  if booleanOpts.contains k || k == "totals" then
    if !yes v && !noVal v && !(k == "totals" && v == "extra") then return c.die invalid
    return c
  if k == "_interactive" && !["","default","sandbox"].contains v then return c.die ("Unknown option argument \"" ++ v ++ "\" for --_interactive option")
  if k == "output" && v != "-" && v.startsWith "-" then return c.die "output file name may not begin with a '-'"
  if k == "output" && prev.has "output" then return c.warn "-f option specified more than once, last value used"
  if regularOpts.contains k then return c
  match k with
  | "print-language" => return c
  | "options" | "options-maybe" =>
    if v == "NONE" && prev.early then
      if prev.on "quiet" then return c
      return c.msg "Notice: No options will be read from files or environment"
    if k == "options-maybe" then return c
    return c.die ("cannot stat \"" ++ v ++ "\" : No such file or directory")
  | "output-format" =>
    if !["json","u-ctags","e-ctags","xref","etags"].contains v then
      return c.die ("unknown output format name supplied for \"output-format=" ++ v ++ "\"")
    let fields := c.fields.map fun a =>
      if ["N","F","P"].contains (col a 0) then
        let fixed := v.endsWith "ctags"
        let enabled := (c.values "fields").foldl (fun b spec => toggle spec (col a 0) (col a 1) b) true
        (a.set 5 (yn fixed)).set 2 (yn (fixed || enabled))
      else a
    let extras := c.extras
    let ptags := c.ptags.map (fun a => if col a 0 == "JSON_OUTPUT_VERSION" then a.set 1 (if v == "json" then "on" else "off") else a)
    return {c with fmt := v, fields, extras, ptags}
  | "sort" =>
    if v != "" && "foldcase".startsWith v.toLower then return {c with sort := 2}
    if v != "" && (yes v || v == "y") then return {c with sort := 1}
    if noVal v || v == "n" then return {c with sort := 0}
    return c.die invalid
  | "format" =>
    let some n := v.toNat? | return c.die invalid
    if n > 2 then return c.die ("Unsupported value for \"" ++ k ++ "\" option")
    return c
  | "excmd" =>
    if v != "" && ("number".startsWith v || v == "no") then return {c with excmd := "number"}
    if v != "" && "pattern".startsWith v then return {c with excmd := "pattern"}
    if v != "" && "mixed".startsWith v then return {c with excmd := "mixed"}
    if v != "" && "combine".startsWith v then return {c with excmd := "combineV2"}
    return c.die (invalid ++ ": " ++ v)
  | "maxdepth" =>
    if v.toNat?.getD 0 == 0 then return c.die "-maxdepth: Invalid maximum recursion depth"
    return c
  | "pattern-length-limit" =>
    if v.toNat?.isNone then return c.die "-pattern-length-limit: Invalid pattern length limit"
    return c
  | "tag-relative" =>
    if !yes v && !noVal v && !["always","never"].contains v then return c.die invalid
    return c
  | "exclude" =>
    return {c with excludes := if v == "" then [] else c.excludes ++ [v]}
  | "exclude-exception" =>
    return {c with exceptions := if v == "" then [] else c.exceptions ++ [v]}
  | "language-force" =>
    let lang := c.lang v
    if v.toLower == "auto" then return {c with force := ""}
    if lang == "" then return c.die (unknownLang v k)
    return {c with force := lang}
  | "languages" => return setLanguage c v
  | "langdef" =>
    let name := left v "{"
    if name == "" then return c.die "No language specified for \"langdef\" option"
    if c.lang name != "" then return c.die ("Language \"" ++ name ++ "\" already defined")
    return {c with langs := c.langs ++ [name]}
  | "langmap" =>
    if v == "default" then return {c with exts := entries "map-extensions", pats := entries "map-patterns"}
    let mut r := c
    for part in v.splitOn "," do
      let l := left part ":"
      r := if c.lang l == "" then r.warn (unknownLang l k) else mapChange r l (right part ":") true
    return r
  | "extra" => return setFlags (c.warn "--extra option is obsolete; use --extras instead") "extras" v
  | "file-scope" =>
    let val := if yes v then "+F" else "-F"
    return setFlags (c.warn ("\"--file-scope\" option is obsolete; use \"--extras=" ++ val ++ "\" instead")) "extras" val
  | "pseudo-tags" => return setPtags c v
  | "_echo" => return {c with err := c.err ++ v ++ "\n"}
  | _ =>
    if k.startsWith "kinds-" then return setKinds c k (drop k 6) v
    if k.endsWith "-kinds" then return setKinds c k (take k (k.length-6)) v
    if ["fields","extras"].contains (left k "-") then return setFlags c k v
    if let some base := langOpts.find? (fun b => k.startsWith (b ++ "-")) then return langOption c k base v
    return c.die ("Unknown option: " ++ (if short then "-" else "--") ++ k)

def shortOpt (c : Cfg) (s : String) : Cfg :=
  match s with
  | "w" => c
  | "?" => option c "help" ""
  | "a" => option c "append" "yes"
  | "e" => option c "output-format" "etags"
  | "x" => option c "output-format" "xref"
  | "R" => option c "recurse" "yes"
  | "u" => option c "sort" "no"
  | "n" => option c "excmd" "number"
  | "N" => option c "excmd" "pattern"
  | "G" => option c "guess-language-eagerly" "yes"
  | "V" => option c "verbose" "yes"
  | "B" => c.record "back" "yes"
  | "F" => c.record "back" "no"
  | _ => c.die ("Unknown option: -" ++ s)

def parseArgs (args : List String) (initial : Cfg := {}) : Cfg := Id.run do
  let mut c := initial
  let mut need := ""
  for a in args do
    if c.stopped then break
    if need != "" then
      c := option c need a true
      need := ""
    else if a.startsWith "--" then
      c := option c (left (drop a 2) "=") (right a "=")
    else if a.startsWith "-" then
      c := {c with early := false}
      if a == "-" then return c.die "Unknown option: -"
      for i in [1:a.length] do
        let k := take (drop a i) 1
        if "foLhID".contains k then
          need := if k == "o" || k == "f" then "output" else k
          if i+1 < a.length then
            c := option c need (drop a (i+1)) true
            need := ""
          break
        c := shortOpt c k
        if c.stopped then break
    else if a != "" then c := {c with files := c.files ++ [a], early := false}
  return c

def finish (c : Cfg) : Cfg := Id.run do
  if c.stopped then return c
  if c.has "etags-include" && c.fmt != "etags" then return c.die "Etags must be enabled to use \"etags-include\" option"
  if c.on "append" && c.stdout then return c.die "append mode is not compatible with tags to stdout"
  if c.force != "" && !c.enabled c.force then return c.die (c.force ++ " parser specified with --language-force is disabled")
  if c.has "_interactive" then return c
  if c.on "filter" then
    let r := if c.on "totals" then c.warn "filter mode disables totals" else c
    return if c.has "output" then r.warn "filter mode ignores output tag file name" else r
  if c.files.isEmpty && !c.has "L" && !c.has "etags-include" then
    if c.on "recurse" then return {c with files := ["."]}
    return c.die "No files specified. Try \"executable --help\"."
  return c

end Tags.Config
