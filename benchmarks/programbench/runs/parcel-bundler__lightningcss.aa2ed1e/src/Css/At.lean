import Css.Types
namespace Css.At
open Css.Types

def after (s : String) (n : Nat) := (s.drop n).toString
def before (s : String) (n : Nat) := (s.take n).toString
def inner (s : String) := ((s.drop 1).dropEnd 1).toString
def par (s : String) := "(" ++ s ++ ")"
def wordsOf (s : String) := (s.toList.map fun c => if c.isWhitespace then ' ' else c)
  |> String.ofList |> (·.splitOn " ") |> List.filter (!·.isEmpty)

-- Browserslist projects to the oldest selected major for each browser.
def canon (name : String) : String :=
  match name.toLower with
  | "ff" | "fx" => "firefox"
  | "ios" => "ios_saf"
  | "explorer" => "ie"
  | "explorermobile" => "ie_mob"
  | "operamini" => "op_mini"
  | "operamobile" => "op_mob"
  | "chromeandroid" => "and_chr"
  | "firefoxandroid" => "and_ff"
  | x => x

def limits : List (String × Nat × Nat) :=
  [("chrome",4,141),("firefox",2,143),("safari",3,26),("ios_saf",3,26),("edge",12,139),
   ("ie",5,11),("opera",9,120),("android",2,138),("samsung",4,28),("ie_mob",10,11),
   ("op_mini",0,0),("op_mob",10,80),("and_chr",138,138),("and_ff",140,140),
   ("and_uc",15,15),("and_qq",14,14),("baidu",13,13),("kaios",2,3),("node",0,24)]

def major (s : String) := ((s.splitOn ".").headD "").toNat?
def browserTarget (b : String) (n : Nat) : Targets :=
  match b with
  | "and_chr" => [("chrome",138)]
  | "and_ff" => [("firefox",140)]
  | "ie_mob" | "op_mini" | "op_mob" | "and_uc" | "and_qq" | "baidu" | "kaios" | "node" => []
  | _ => [(b,n)]

def errorText (s : String) := (unwrapMsg "191:56" s).stderr

def version (name op v : String) : Except String Targets := do
  let b := canon name
  let x := (v.splitOn "-").headD v
  let some n := major x | throw "nom"
  if !name.toList.all (fun c => c.isAlpha || c == '_') then throw "nom"
  let tail := String.ofList (v.toList.dropWhile fun c => c.isDigit || c == '.' || c == '-')
  if tail != "" then throw ("Nom" ++ par (json tail))
  let some (_,lo,hi) := limits.find? (·.1 == b)
    | throw ("BrowserNotFound" ++ par (json name))
  let minor := ((x.splitOn ".")[1]?.bind String.toNat?).getD 0
  let missing := match b with
    | "android" => n > 4 && n < 138
    | "chrome" | "firefox" | "ie" | "edge" => minor != 0
    | "safari" => minor > (if n == 3 || n == 5 then 2 else if n <= 14 then 1 else 6)
    | _ => false
  if op == "" && !v.contains "-" && lo != hi &&
     (missing || n < lo || n > hi || (["ios_saf","safari"].contains b && (n > 18 && n < 26 ||
       ((x.splitOn ".")[1]?.bind String.toNat?).getD 0 > 8)) || (b == "edge" && n > 18 && n < 79)) then
    throw ("UnknownBrowserVersion" ++ par (json name ++ ", " ++ json v))
  let start := match op with
    | "<" | "<=" => lo
    | ">" => n + 1
    | _ => max n lo
  return if start > hi || (op == "<" && n <= lo) then [] else browserTarget b start

def common : Targets :=
  [("chrome",126),("firefox",128),("safari",16),("ios_saf",16),("edge",133)]

def lastVersions (count : String) (name : String) : Except String Targets := do
  let some n := count.toNat? | throw "nom"
  if name.isEmpty then
    return [("chrome",139-n),("firefox",141-n),("safari",18),("ios_saf",18),("edge",139-n),("ie",max 5 (12-n))]
  let b := canon name
  let some (_,lo,hi) := limits.find? (·.1 == b)
    | throw ("BrowserNotFound" ++ par (json name))
  let v := match b with
    | "safari" | "ios_saf" => 18
    | "chrome" => 139-n
    | "firefox" => 141-n
    | _ => hi+1-n
  return browserTarget b (max lo v)

def queryOne (s : String) : Except String Targets := do
  let q := s.toLower
  if q == "defaults" then return common
  if q == "dead" then return [("ie",5),("android",2)]
  if q == "firefox esr" || q == "ff esr" then return [("firefox",128)]
  if q == "safari tp" then return [("safari",26)]
  if q == "op_mini all" || q == "current node" then return []
  if q.contains "%" && (q.startsWith ">" || q.startsWith "<" || q.startsWith "cover ") then
    let num := trim (((q.splitOn "%").headD "").replace ">" "" |>.replace "<" "" |>.replace "=" "")
    if num.startsWith "0.1" || num.startsWith "0.2" || num.startsWith "0.0" then
      return [("ie",11),("chrome",109),("safari",16),("ios_saf",if num == "0.25" then 16 else 13)]
    if (major num).getD 0 >= 1 then return [("chrome",131),("ios_saf",18)]
    return common
  if q.startsWith "since " || q.startsWith "supports " || q.startsWith "fully supports " then return common
  if q.startsWith "last " && (q.endsWith "version" || q.endsWith "versions") then
    match wordsOf (s.replace " major " " ") with
    | [_,n,_] => return ← lastVersions n ""
    | [_,n,b,_] => return ← lastVersions n b
    | _ => throw "nom"
  for op in [">=","<=",">","<"] do
    if let [b,v] := s.splitOn op then return ← version (trim b) op (trim v)
  match wordsOf s with
  | [b,v] => version b "" v
  | _ => throw "nom"

def targets (query : String) : Except String Targets := do
  if trim query == "" then return []
  let mut acc : Targets := []
  let mut first := true
  for part in ((query.replace " or " ",").replace " and " ",").splitOn "," do
    let raw := trim part
    let neg := raw.toLower.startsWith "not "
    let q := if neg then trim (after raw 4) else raw
    match queryOne q with
    | .error msg =>
      let m := if msg == "nom" then "Nom" ++ par (json (if first then "" else "," ++ part)) else msg
      throw (errorText m)
    | .ok ts =>
      if neg && first then throw (errorText ("NotAtFirst" ++ par (json raw)))
      if neg then
        acc := acc.filter fun (b,n) =>
          if q == "dead" then b != "ie" && !(b == "android" && n <= 4)
          else !ts.any (fun (k,v) => k == b && (n == v || q.contains "<"))
      else
        for (b,n) in ts do
          match acc.lookup b with
          | some old => acc := acc.map fun (k,v) => (k,if k == b then min old n else v)
          | none => acc := acc ++ [(b,n)]
    first := false
  return acc

-- Split only at top level, retaining whitespace and escape sequences in
-- functions, quoted strings and parenthesized conditions.
def tokens (s : String) (sep : Char → Bool := Char.isWhitespace) : List String := Id.run do
  let mut quote := ' '
  let mut escaped := false
  let mut depth := 0
  let mut tok := ""
  let mut acc := []
  for c in s.toList do
    if escaped then escaped := false
    else if c == '\\' then escaped := true
    else if quote != ' ' then
      if c == quote then quote := ' '
    else if c == '"' || c == '\'' then quote := c
    else if c == '(' || c == '[' then depth := depth + 1
    else if c == ')' || c == ']' then depth := depth - 1
    else if depth == 0 && sep c then
      if trim tok != "" then acc := trim tok :: acc
      tok := ""
      continue
    tok := tok.push c
  if trim tok != "" then acc := trim tok :: acc
  return acc.reverse

def csv (s : String) := tokens s (· == ',')
def activates (o : Options) := o.custom && (!o.targets.isEmpty || o.browsers || o.query != "")

def unsupported (o : Options) (chrome ff safari opera samsung : Nat) : Bool :=
  o.targets.any fun (b,n) =>
    n < match b with
    | "chrome" | "edge" | "android" => chrome
    | "firefox" => ff
    | "safari" | "ios_saf" => safari
    | "opera" => opera
    | "samsung" => samsung
    | _ => 999

def oldMQ (o : Options) (interval : Bool := false) :=
  let saf := if o.query == "defaults" || ["16.4","16.5","16.6","16.7"].any (o.query.contains ·) then 16 else 17
  unsupported o 104 (if interval then 102 else 63) saf 91 20

def webkitRes (o : Options) := isOld o "safari" 16 || isOld o "ios_saf" 16 ||
  isOld o "chrome" 29 || isOld o "android" 5

structure Ctx where
  o : Options
  val : String → String → String
  customs : Decls := []
  sup : Bool := false
  wk : Bool := false
  imp : Bool := false

structure Cond where
  body : String
  op : String := ""
  err : Option String := none
  -- A nonempty media type must precede the feature conditions.
  media : String := ""
  deriving Inhabited, Repr

def atom (s : String) : Cond := { body := s }

def combine (op : String) (cs : List Cond) : Cond :=
  match cs with
  | [x] => x
  | _ =>
    let parts := cs.filterMap fun c =>
      if c.body.isEmpty then none else
      some (if c.op == "" || c.op == op then c.body else par c.body)
    { op, body := String.intercalate (" " ++ op ++ " ") parts,
      media := (cs.find? (·.media != "")).map Cond.media |>.getD ""
      err := cs.findSome? Cond.err }

def negate (c : Cond) : Cond :=
  if c.op == "not" then { c with op := "", body := after c.body 4 }
  else { c with op := "not", body := "not " ++ (if c.op == "" then c.body else par c.body) }

def flipped : String → String
  | ">" => "<" | "<" => ">" | "<=" => ">=" | ">=" => "<=" | x => x

def opposite : String → String
  | ">" => "<=" | "<" => ">=" | "<=" => ">" | ">=" => "<" | x => x

def dec (s : String) :=
  let t := if s.contains "." then
    ((s.dropEndWhile (· == '0')).dropEndWhile (· == '.')).toString else s
  if t.startsWith "0." then after t 1 else if t == "" then "0" else t

def dimension (ctx : Ctx) (s : String) : String :=
  let a := (s.takeWhile fun c => c.isDigit || c == '.').toString
  let u := (after s a.length).toLower
  if s.contains "(" then ctx.val "width" s
  else if a == "" then s
  else if dec a == "0" then "0"
  else if u == "dppx" || u == "x" then
    dec a ++ (if unsupported ctx.o 68 62 16 55 10 then "dppx" else "x")
  else dec a ++ u

def mediaVal (ctx : Ctx) (s : String) :=
  match tokens s (· == '/') with
  | [a,b] =>
    let d := dimension ctx b
    dimension ctx a ++ (if d == "1" then "" else sp ctx.o ++ "/" ++ sp ctx.o ++ d)
  | _ => dimension ctx (trim s)

def ratioVal (s : String) :=
  if s.endsWith "dpi" then
    let n := ((s.dropEnd 3).toString.toNat?).getD 0
    dec (toString (n/96) ++ "." ++ after (toString (1000000 + n%96 * 1000000 / 96)) 1)
  else (s.takeWhile fun c => c.isDigit || c == '.').toString

def compareFeature (ctx : Ctx) (key op v : String) (neg interval : Bool) : Cond := Id.run do
  let gap := sp ctx.o
  let op := if neg then opposite op else op
  let wk := ctx.wk && key == "resolution" && op != ":" && op != "="
  let key := if wk then "-webkit-device-pixel-ratio" else key
  let v := if wk then ratioVal v else v
  if op != ":" && !(oldMQ ctx.o interval) then
    return atom (par (key ++ gap ++ op ++ gap ++ v))
  let pre := match op with
    | ">=" | "<" => "min-"
    | "<=" | ">" => "max-"
    | _ => ""
  let name := if key.startsWith "-webkit-" then "-webkit-" ++ pre ++ after key 8 else pre ++ key
  let c := atom (par (name ++ ":" ++ gap ++ v))
  return if op == "<" || op == ">" || (neg && op == ":") then negate c else c

def feature (ctx : Ctx) (s : String) (neg : Bool) : Cond := Id.run do
  let gap := sp ctx.o
  let val := mediaVal ctx
  let parts := (s.replace "<" "§<§" |>.replace ">" "§>§" |>.replace "=" "§=§"
    |>.replace "§§=§" "=§").splitOn "§" |>.map trim
  match parts with
  | [a,op,b,op',c] =>
    let key := b.toLower
    let result := if oldMQ ctx.o true then
        combine "and" [compareFeature ctx key (flipped op) (val a) false true,
          compareFeature ctx key op' (val c) false true]
      else atom (par (String.intercalate gap [val a,op,key,op',val c]))
    return if neg then negate result else result
  | [a,op,b] =>
    if (a.toList.headD ' ').isDigit || a.startsWith "." || a.contains "/" || a.contains "(" then
      return compareFeature ctx b.toLower (flipped op) (val a) neg false
    return compareFeature ctx a.toLower op (val b) neg false
  | _ =>
    if let [k,v] := tokens s (· == ':') then
      let k := k.toLower
      let key := if k.startsWith "-webkit-" then after k 8 else k
      let base := after key 4
      if (key.startsWith "min-" || key.startsWith "max-") &&
        ["width","height","device-width","device-height","aspect-ratio","device-aspect-ratio",
          "color","color-index","monochrome","resolution","device-pixel-ratio","inline-size","block-size"].contains base then
        let name := if k.startsWith "-webkit-" then "-webkit-" ++ base else base
        return compareFeature ctx name (if key.startsWith "min-" then ">=" else "<=") (val v) neg false
      return compareFeature ctx k ":" (val v) neg false
    let c := atom (par (if s.startsWith "--" then s else s.toLower))
    return if neg then negate c else c

def supportsPrefixes (o : Options) (key : String) : List String :=
  let old := isOld o
  let apple := fun n => old "safari" n || old "ios_saf" n
  let wk := match key with
    | "user-select" => apple 999 || old "chrome" 54 || old "android" 54
    | "appearance" => apple 15 || old "chrome" 84 || old "android" 84
    | "backdrop-filter" => apple 18 && o.targets.any (fun (b,n) => ["safari","ios_saf"].contains b && n >= 9)
    | "hyphens" => apple 17
    | "transform" | "transform-origin" | "animation" | "animation-name" => apple 9 || old "chrome" 36
    | "filter" => apple 10 || old "chrome" 53
    | "clip-path" => apple 14 || old "chrome" 55
    | "mask" | "mask-image" => apple 16 || old "chrome" 120
    | "flex" | "flex-direction" | "flex-wrap" | "align-items" | "justify-content" => apple 9
    | _ => false
  let moz := match key with
    | "user-select" => old "firefox" 69
    | "appearance" => old "firefox" 80
    | "hyphens" => old "firefox" 43
    | _ => false
  let ms := (old "ie" 12 || old "edge" 19) && ["user-select","appearance","hyphens"].contains key
  (if wk then ["-webkit-"] else []) ++ (if moz then ["-moz-"] else []) ++
    (if ms then ["-ms-"] else []) ++ [""]

def declaration (ctx : Ctx) (s : String) : String :=
  let k := (s.splitOn ":").headD ""
  let key := if trim k |>.startsWith "--" then trim k else (trim k).toLower
  if !s.contains ":" then s else
  let v := ((s.drop (k.length+1)).trimAsciiStart).toString
  let value := if ctx.sup then v else ctx.val key (trim v)
  let props := if ctx.sup && !ctx.imp then supportsPrefixes ctx.o key else [""]
  let mk := fun p => p ++ key ++ ":" ++ sp ctx.o ++ value
  if props.length <= 1 then mk "" else
    String.intercalate " or " (props.map fun p => par (mk p))

def condFuel (ctx : Ctx) (s : String) :=
  ctx.customs.foldl (fun n d => n+d.2.length+3) (s.length+3)

-- Parenthesized conditions form a precedence tree. Recurse only on nested
-- groups or custom media definitions, keeping an active expansion stack.
def condition (ctx : Ctx) : Nat → List String → Bool → String → Cond
  | 0, _, _, s => atom s
  | n+1, seen, neg, raw => Id.run do
    let s := trim raw
    let recurse := condition ctx n seen
    let negIf := fun c => if neg then negate c else c
    let parts := csv s
    if parts.length > 1 then
      return negIf (combine "or" (parts.map (recurse false)))
    let ws := tokens s
    let lead := ws.headD ""
    let low := lead.toLower
    if !ctx.sup && !lead.contains "(" && (low != "not" ||
        (ws.length > 1 && !((ws[1]?.getD "").contains "("))) then
      let qual := low == "not" || low == "only"
      let media := if qual then low ++ " " ++ (ws[1]?.getD "").toLower else low
      let rest := ws.drop (if qual then 3 else 2)
      let c := if rest.isEmpty then atom "" else recurse false (String.intercalate " " rest)
      if media == "all" && !c.body.isEmpty then return negIf c
      return { (negIf c) with media }
    if low == "not" then
      return recurse (!neg) (trim (after s 3))
    if ws.length > 1 then
      let op := if ws.any (fun x => x.toLower == "or") then "or" else "and"
      let nodes := (ws.filter (fun x => x.toLower != op)).map (recurse false)
      return negIf (combine op nodes)
    if !ctx.sup && s.toLower.startsWith "style(" then
      return negIf (atom ("style" ++ par (declaration ctx (trim (inner (after s 5))))))
    if !s.startsWith "(" then return negIf (atom s)
    let body := inner s
    let x := trim body
    if x.startsWith "(" || x.toLower.startsWith "not " || x.startsWith "selector(" ||
       x.startsWith "style(" then
      return recurse neg x
    if ctx.sup then return negIf (atom (par (declaration ctx body)))
    if activates ctx.o && !ctx.imp && x.startsWith "--" && !(x.contains ":") then
      let errorCond := fun kind => { (atom s) with err := some (kind ++ " { name: " ++ json x ++ " }") }
      if seen.contains x then return errorCond "CircularCustomMedia"
      let some defn := ctx.customs.lookup x | return errorCond "CustomMediaNotDefined"
      return condition ctx n (x::seen) neg defn
    return feature ctx x neg

def showCond (c : Cond) : String :=
  if c.media == "" then c.body
  else if c.body == "" then c.media
  else c.media ++ " and " ++ (if c.op == "or" then par c.body else c.body)

def render (ctx : Ctx) (s : String) :=
  showCond (condition ctx (condFuel ctx s) [] false s)

def mediaList (ctx : Ctx) (s : String) : String :=
  String.intercalate (comma ctx.o) ((csv s).flatMap fun q =>
    let m := render ctx q
    if webkitRes ctx.o && !ctx.imp && m.contains "resolution" then
      let wk := render {ctx with wk := true} q
      if wk == m then [m] else [wk,m]
    else [m])

def customError (o : Options) (customs : Decls) (raw : String) : Option String :=
  if activates o && raw.toLower.startsWith "@media" then
    let ctx : Ctx := {o, val := fun _ s => s, customs := customs.reverse}
    (csv (after raw 6)).findSome? fun q => (condition ctx (condFuel ctx q) [] false q).err
  else none

def resource (s : String) : String :=
  let path := if s.toLower.startsWith "url(" then trim (inner (after s 3)) else s
  json (unquote path)

def suffix (s : String) := if s.isEmpty then "" else " " ++ s

def importHeader (ctx : Ctx) (s : String) : String := Id.run do
  let path :: tail := tokens s | return "@import"
  let mut args := tail
  let mut str := "@import " ++ resource path
  if let next :: rest := args then
    if next.toLower == "layer" || next.toLower.startsWith "layer(" then
      let layer := if next.toLower == "layer" then "layer"
        else "layer" ++ par (trim (inner (after next 5)))
      str := str ++ " " ++ layer
      args := rest
  if let next :: rest := args then
    if next.toLower.startsWith "supports(" then
      let body := trim (inner (after next 8))
      let sup := { ctx with sup := true, imp := true }
      let text := if body.startsWith "(" || body.startsWith "not " || body.startsWith "selector(" then
          let val := render sup body
          if val.startsWith "(" && (tokens val).length == 1 then inner val else val
        else declaration sup body
      str := str ++ " supports" ++ par text
      args := rest
  return str ++ suffix (mediaList { ctx with imp := true } (String.intercalate " " args))

def keyframeName (name : String) : String :=
  let n := unquote name
  if name == n then n
  else if ["none","initial","inherit","unset","revert","revert-layer","default",""].contains n.toLower then json n
  else
    let escaped := n.toList.foldl (fun a c => if c.isAlphanum || c == '-' || c == '_' || c.toNat > 127 then
        a.push c else (a.push '\\').push c) ""
    if (n.toList.headD ' ').isDigit then
      "\\3" ++ before n 1 ++ " " ++ after escaped 1
    else escaped

def scopeSelector (o : Options) (s : String) :=
  if !s.startsWith "(" then s else
    let sel := String.intercalate (comma o) (csv (inner s))
    par ([">","+","~"].foldl (fun a op =>
      ((a.replace (" " ++ op) op).replace (op ++ " ") op).replace op (sp o ++ op ++ sp o)) sel)

def header (o : Options) (value : String → String → String) (customs : Decls) (raw : String) : String :=
  let atName := (raw.takeWhile fun c => c == '@' || c == '-' || c == '_' || c.isAlphanum).toString
  let name := atName.toLower
  let s := trim (after raw atName.length)
  let ctx : Ctx := {o, val := value, customs := customs.reverse}
  let generic := atName ++ suffix (if o.mini then String.intercalate " " (wordsOf s) else s)
  match name with
  | "@charset" => ""
  | "@import" => importHeader ctx s
  | "@namespace" =>
    match tokens s with
    | [ns,url] => name ++ " " ++ ns ++ " " ++ resource url
    | _ => name ++ " " ++ resource s
  | "@media" =>
    let rendered := mediaList ctx s
    if rendered == "not all" then "" else name ++ suffix rendered
  | "@custom-media" =>
    if !o.custom then generic
    else if activates o then ""
    else
      let id := (tokens s).headD ""
      name ++ " " ++ id ++ suffix (mediaList ctx (trim (after s id.length)))
  | "@supports" => name ++ " " ++ render { ctx with sup := true } s
  | "@container" =>
    let first := (tokens s).headD ""
    let id := if first.contains "(" || first == "not" then "" else first
    let modern := { ctx with o := {o with targets := [], custom := false} }
    name ++ suffix id ++ suffix (render modern (trim (after s id.length)))
  | "@layer" | "@page" =>
    let list := String.intercalate (comma o) (csv s)
    name ++ (if o.mini && s.startsWith ":" then list else suffix list)
  | "@scope" =>
    let text := String.intercalate " " ((tokens s).map (scopeSelector o))
    name ++ (if o.mini && s.startsWith "(" then text else suffix text)
  | "@keyframes" | "@-webkit-keyframes" | "@-moz-keyframes" | "@-o-keyframes" | "@-ms-keyframes" =>
    name ++ suffix (keyframeName s)
  | "@font-face" | "@font-feature-values" | "@font-palette-values" | "@property" | "@counter-style"
  | "@starting-style" | "@view-transition" | "@viewport" => name ++ suffix s
  | _ => generic

end Css.At
