import Css.Types
namespace Css.Decl
open Css.Types

-- Split at top-level separators only (e.g. calc and quoted names are opaque).
def split (s : String) (sep : Char := ' ') : List String := Id.run do
  let mut q := ' '
  let mut esc := false
  let mut depth := 0
  let mut acc := []
  let mut part := ""
  for c in s.toList do
    if esc then esc := false
    else if c == '\\' then esc := true
    else if q != ' ' then
      if c == q then q := ' '
    else if c == '"' || c == '\'' then q := c
    else if c == '(' then depth := depth+1
    else if c == ')' then depth := depth-1
    else if depth == 0 && (c == sep || (sep == ' ' && c.isWhitespace)) then
      if trim part != "" then acc := trim part :: acc
      part := ""
      continue
    part := part.push c
  if trim part != "" then acc := trim part :: acc
  return acc.reverse

def join (xs : List String) := String.intercalate " " (xs.filter (· != ""))
def slash (o : Options) := sp o ++ "/" ++ sp o
def short (vs : List String) := join <| match vs with
  | [a,b,c,d] => if d != b then vs else if a != c then [a,b,c] else if a == b then [a] else [a,b]
  | [a,b] => if a == b then [a] else vs
  | _ => vs

def expand (vs : List String) := match vs with
  | [a] => [a,a,a,a]
  | [a,b] => [a,b,a,b]
  | [a,b,c] => [a,b,c,b]
  | _ => vs

def get (ds : Decls) (k : String) := (ds.lookup k).getD ""
def put (ds : Decls) (k v : String) : Decls :=
  if ds.any (·.1 == k) then ds.map fun (p,w) => (p, if p == k then v else w)
  else ds ++ [(k,v)]
def ordered (ds : Decls) (ks : List String) : Decls :=
  ks.filterMap fun k => (ds.lookup k).map (k,·)

def old (o : Options) (c s f : Nat) :=
  o.targets.any fun (b,n) => match b with
    | "chrome" | "android" => n < c
    | "safari" | "ios_saf" => n < s
    | "firefox" => n < f
    | "ie" => true
    | "edge" => n < c
    | "opera" => n + 13 < c
    | _ => false

def groups := ["direction","unicode-bidi","background","border","outline","flex","grid","align","size",
  "margin","padding","scroll-margin","scroll-padding","font","text-decoration","text-emphasis","list-style",
  "transition","animation","display","position","inset","overflow","transform","box-shadow","mask","container"]

def sizes := split "width min-width max-width height min-height max-height block-size min-block-size max-block-size inline-size min-inline-size max-inline-size"
def sides := split "top right bottom left"
def flexes := split "flex-flow flex-direction flex-wrap flex flex-grow flex-shrink flex-basis order"
def aligns := split "place-content align-content justify-content place-self align-self justify-self place-items align-items justify-items gap row-gap column-gap"
def fonts := split "font font-family font-size font-style font-variant-caps font-weight font-stretch line-height"
def bg := split "background background-color background-image background-position background-position-x background-position-y background-repeat background-size background-attachment background-origin background-clip"
def grid := split "grid grid-area grid-row grid-column grid-template grid-template-rows grid-template-columns grid-template-areas grid-auto-rows grid-auto-columns grid-auto-flow grid-row-start grid-row-end grid-column-start grid-column-end"

def belongs (p g : String) := p == g || p.startsWith (g ++ "-")
def group (p : String) : String := Id.run do
  if p == "overflow-x" || p == "overflow-y" then return "overflow"
  if sizes.contains p then return "size"
  if sides.contains p then return "inset"
  if flexes.contains p then return "flex"
  if aligns.contains p then return "align"
  if fonts.contains p then return "font"
  if bg.contains p then return "background"
  if grid.contains p then return "grid"
  if ["translate","rotate","scale"].contains p then return "transform"
  if ["outline-offset","border-collapse","border-spacing"].contains p then return ""
  for g in groups do
    if p == g || (belongs p g && !["background","grid","overflow","transform","font","position"].contains g) then return g
  return ""

def logical (k : String) := k.contains "-inline" || k.contains "-block" || k.startsWith "inline-size" || k.startsWith "block-size"

def pairMerge (ds : Decls) (k a b : String) (combine : Bool) : Decls := Id.run do
  let mut x := ""
  let mut y := ""
  for (p,v) in ds do
    if p == k then
      let vs := split v
      if k.startsWith "place-" && (v.endsWith "baseline" || v.startsWith "safe " || v.startsWith "unsafe ") then
        x := v
        y := v
      else
        x := vs.headD v
        y := vs[1]?.getD x
    else if p == a then x := v
    else if p == b then y := v
  if combine && x != "" && y != "" then return [(k,if x == y then x else x ++ " " ++ y)]
  return [(a,x),(b,y)].filter (·.2 != "")

def rect (o : Options) (g : String) (ds : Decls) : Decls := Id.run do
  let names := if g == "inset" then sides else sides.map (g ++ "-" ++ ·)
  let mut vals : Decls := []
  for (p,v) in ds do
    if p == g then
      vals := names.zip (expand (split v))
    else if names.contains p then vals := put vals p v
  let mut out := if vals.length == 4 && !(g == "inset" && old o 87 15 66) then
      [(g,short ((ordered vals names).map Prod.snd))]
    else ordered vals ([0,2,3,1].map fun i => names[i]?.getD "")
  for axis in ["block","inline"] do
    let k := g ++ "-" ++ axis
    let a := k ++ "-start"
    let b := k ++ "-end"
    if old o 69 13 41 || (g == "inset" && old o 87 15 66) then
      let start := if axis == "block" then 0 else 3
      for (p,v) in pairMerge ds k a b false do
        let i := if p == a then start else if start == 0 then 2 else 1
        out := out ++ [(names[i]?.getD p,v)]
    else out := out ++ pairMerge ds k a b (!old o 87 15 66)
  return out

def corners := split "border-top-left-radius border-top-right-radius border-bottom-right-radius border-bottom-left-radius"
def radial (o : Options) (ds : Decls) : Decls := Id.run do
  let mut vals : Decls := []
  for (k,v) in ds do
    if k == "border-radius" then
      let ax := split v '/'
      let x := expand (split (ax.headD v))
      let y := expand (split (ax[1]?.getD (ax.headD v)))
      vals := corners.zip ((x.zip y).map fun (a,b) => short [a,b])
    else if corners.contains k then vals := put vals k (short (split v))
  let orderedVals := ordered vals corners
  if orderedVals.length != 4 then return orderedVals
  let vs := orderedVals.map (fun p => split p.2)
  let x := short (vs.map (·.headD ""))
  let y := short (vs.map (·.getLast?.getD ""))
  return [("border-radius",if x == y then x else x ++ slash o ++ y)]

def borderParts (v : String) : List String := Id.run do
  let mut w := "medium"
  let mut s := "none"
  let mut c := "currentColor"
  for t in split v do
    if ["solid","dashed","dotted","double","inset","outset","groove","ridge","hidden","none","auto"].contains t then s := t
    else if ["medium","thin","thick"].contains t || (t.toList.headD ' ').isDigit || t.startsWith "." || t.startsWith "calc(" then w := t
    else if t.toLower != "currentcolor" then c := t
  return [w,s,c]

def borderStr (vs : List String) :=
  let s := join (vs.filter fun t => !["medium","none","currentColor","currentcolor"].contains t)
  if s.isEmpty then "none" else s

def attrs := ["width","style","color"]
def outline (ds : Decls) : Decls := Id.run do
  let ks := attrs.map ("outline-" ++ ·)
  let mut d := []
  for (k,v) in ds do
    if k == "outline" then d := ks.zip (borderParts v)
    else d := put d k v
  if d.length == 3 then return [("outline",borderStr ((ordered d ks).map Prod.snd))]
  return ordered d ks

-- Normalize the four side records before choosing compact covering shorthands.
def borders (o : Options) (ds : Decls) : Decls := Id.run do
  let names := sides.map ("border-" ++ ·)
  let cols := attrs.map ("border-" ++ ·)
  let mut other := []
  let mut vals := []
  for (k,v) in ds do
    if k == "border" || names.contains k then
      for n in names do
        if k == "border" || n == k then
          for (a,w) in attrs.zip (borderParts v) do vals := put vals (n ++ "-" ++ a) w
    else if cols.contains k then
      for (n,w) in names.zip (expand (split v)) do vals := put vals (n ++ (k.drop 6).toString) w
    else if names.any (fun n => belongs k n) then vals := put vals k v
    else if !corners.contains k && k != "border-radius" then other := put other k v
  let ns := ["border-top","border-bottom","border-left","border-right"]
  let row := fun n => attrs.map (fun a => get vals (n ++ "-" ++ a))
  let mut out : Decls := []
  let mut doneCols : List String := []
  let rows := ns.map row
  let count := fun (vs : List String) => (rows.filter (· == vs)).length
  let base := rows.foldl (fun a b => if count b > count a then b else a) (rows.headD [])
  let full := vals.length == 12
  let common := full && count base >= 2
  if common then out := [("border",borderStr base)]
  for (a,t) in attrs.zip (if common then base else ["","",""]) do
    let vs := names.map (fun n => get vals (n ++ "-" ++ a))
    if (!full && !vs.contains "") || (common && (vs.filter (· != t)).length >= 2 && (rows.all fun r => ((r.zip base).filter (fun p => p.1 != p.2)).length <= 1)) then
      out := out ++ [("border-" ++ a,short vs)]
      doneCols := a :: doneCols
  for n in ns do
    let vs := row n
    let cs := (attrs.zip vs).filter fun (a,t) => t != "" && !doneCols.contains a && (!common || get (attrs.zip base) a != t)
    if cs.length == 3 || (common && cs.length == 2) then out := out ++ [(n,borderStr vs)]
    else out := out ++ cs.map (fun (a,t) => (n ++ "-" ++ a,t))
  return out ++ other ++ radial o ds

def flexStr (x y z : String) :=
  if x == "0" && y == "0" && z == "auto" then "none"
  else if x == "1" && y == "1" && z != "0%" && z != "0" then z
  else if z == "0" then join [x,y,z]
  else join [x, if y == "1" then "" else y, if z == "0%" then "" else z]

def flexible (ds : Decls) : Decls := Id.run do
  let mut d := []
  for (k,v) in ds do
    if k == "flex-flow" then
      let ws := split v
      d := put d "flex-direction" ((ws.find? fun t => t.startsWith "row" || t.startsWith "column").getD "row")
      d := put d "flex-wrap" ((ws.find? fun t => t.contains "wrap").getD "nowrap")
    else if k == "flex" then
      let (x,y,z) := match split v with
        | ["none"] => ("0","0","auto")
        | [a,b,c] => (a,b,c)
        | [a,b] => if b.toNat?.isSome then (a,b,"0%") else (a,"1",b)
        | _ => if v.toNat?.isSome || v.startsWith "." then (v,"1","0%") else ("1","1",v)
      d := put (put (put d "flex-grow" x) "flex-shrink" y) "flex-basis" z
    else d := put d k v
  let mut out := ordered d ["flex-direction","flex-wrap"]
  if let [(_,x),(_,y)] := out then
    out := [("flex-flow",if y == "nowrap" then x else if x == "row" then y else join [x,y])]
  let f := ordered d ["flex-grow","flex-shrink","flex-basis"]
  if let [(_,x),(_,y),(_,z)] := f then out := out ++ [("flex",flexStr x y z)]
  else out := out ++ f
  return out ++ ordered d ["order"]

def web := "-webkit-"
def moz := "-moz-"
def ms := "-ms-"
def vendors := [web,moz,ms,"-o-"]
def unpref (k : String) := match vendors.find? (k.startsWith ·) with
  | some p => (k.drop p.length).toString
  | none => k

def prefs (o : Options) (k v : String) : List String := Id.run do
  let mut w := false
  let mut f := false
  let mut m := false
  for (b,n) in o.targets do
    let sa := b == "safari" || b == "ios_saf"
    let ch := b == "chrome" || b == "android" || b == "edge" && n >= 79
    let ff := b == "firefox"
    let ie := b == "ie" && n >= 10 || b == "edge" && n <= 18
    let wk := fun (c s : Nat) => (ch && n < c) || (sa && n < s)
    let (a,d,e) :=
      if k == "user-select" then (sa || wk 54 0,ff && n < 69,ie)
      else if k == "appearance" then (wk 84 16,ff && n < 80,ie || b == "ie")
      else if k == "hyphens" then (sa && n < 17 && n >= 6,ff && n < 43,ie)
      else if k == "text-size-adjust" then (b == "ios_saf",ff,ie)
      else if k == "filter" then (wk 53 10,false,false)
      else if k == "backdrop-filter" then ((sa && n >= 9 && n < 18) || (b == "edge" && n <= 18),false,false)
      else if k == "clip-path" then (wk 55 10,false,false)
      else if k == "background-clip" && v.contains "text" then (wk 120 14,false,false)
      else if k == "position" && v == "sticky" then (sa && (n >= 7 || (b == "ios_saf" && n == 6)) && n < 13,false,false)
      else if k == "backface-visibility" then (wk 36 16,false,false)
      else if ["transform","transform-origin","perspective","perspective-origin"].contains k then
        (wk 36 9,ff && n < 16,b == "ie" && n <= 9 && k.startsWith "transform")
      else if belongs k "mask" then (wk 120 16,false,false)
      else if belongs k "animation" then (wk 43 9,ff && n < 16,false)
      else if k == "box-shadow" then (wk 10 6 && !(b == "android" && n >= 4),ff && n < 4,false)
      else if belongs k "transition" then (wk 26 7 && !(b == "android" && o.query.contains "4.4"),ff && n < 16,false)
      else if (k == "display" && ["flex","inline-flex"].contains v) || flexes.contains k ||
          ["justify-content","align-content","align-items","align-self"].contains k then
        (wk 29 9 && !(b == "android" && o.query.contains "4.4"),false,b == "ie" && n == 10)
      else if (belongs k "text-decoration" && (k != "text-decoration" || v.contains " ")) || belongs k "text-emphasis" then
        (sa && n < 18,false,false)
      else if sizes.contains k then
        if v == "stretch" then (ch || sa,ff,false)
        else if ["fit-content","max-content","min-content"].contains v then
          (wk 46 (if b == "ios_saf" then 13 else 11),ff && n < 66,false)
        else (false,false,false)
      else (false,false,false)
    w := w || a
    f := f || d
    m := m || e
  return ([if w then web else "",if f then moz else "",if m then ms else ""]).filter (· != "")

def vendorPair (p k v : String) : String × String :=
  if k == "position" || k == "display" then (k,p ++ v ++ if p == ms then "box" else "")
  else if sizes.contains k then (k,p ++ (if v == "stretch" then if p == web then "fill-available" else "available" else v))
  else if p == ms && (aligns.contains k || flexes.contains k) then
    let key := match k with
      | "order" => "flex-order"
      | "flex-grow" => "flex-positive"
      | "flex-shrink" => "flex-negative"
      | "flex-basis" => "flex-preferred-size"
      | "align-content" => "flex-line-pack"
      | "justify-content" => "flex-pack"
      | "align-items" => "flex-align"
      | "align-self" => "flex-item-align"
      | _ => k
    (ms ++ key, ((v.replace "flex-" "").replace "space-between" "justify").replace "space-around" "distribute")
  else (p ++ k,v)

def flexLegacy (o : Options) (k v : String) : Decls := Id.run do
  let wk := isOld o "safari" 7 || isOld o "ios_saf" 7 || isOld o "chrome" 21 ||
    (isOld o "android" 5 && !o.query.contains "4.4")
  if k == "display" && ["flex","inline-flex"].contains v && wk then
    return [(k, if v == "flex" then "-webkit-box" else "-webkit-inline-box")]
  let vendors := (if wk then [web] else []) ++ (if isOld o "firefox" 22 then [moz] else [])
  let mut ds : Decls := []
  for s in vendors do
    let box := s ++ "box-"
    if k == "flex-flow" || k == "flex-direction" then
      ds := ds ++ [(box ++ "orient",if v.contains "column" then "vertical" else "horizontal"),
        (box ++ "direction",if v.contains "reverse" then "reverse" else "normal")]
    if k == "flex" || k == "flex-grow" then
      let n := (split v).headD "1"
      ds := ds ++ [(box ++ "flex",if n == "none" then "0" else if n == "auto" then "1" else n)]
    if k == "order" then ds := ds ++ [(box ++ "ordinal-group",v)]
    if k == "justify-content" && !["space-around","space-evenly"].contains v then
      ds := ds ++ [(box ++ "pack",(v.replace "flex-" "").replace "space-between" "justify")]
    if k == "align-items" then ds := ds ++ [(box ++ "align",v.replace "flex-" "")]
  return ds

def withPrefixes (o : Options) (k v : String) : Decls := Id.run do
  let mut v := v
  if (k == "font-family" || k == "font") && v.contains "system-ui" &&
     (old o 56 10 92 || o.query == "defaults") then
    let extra := ["-apple-system","BlinkMacSystemFont","Segoe UI","Roboto","Noto Sans","Ubuntu","Cantarell","Helvetica Neue"]
    v := String.intercalate (comma o) <| ((split v ',').flatMap fun x => if x.endsWith "system-ui" then x :: extra else [x]).eraseDups
  if (k == "transition" || k == "transition-property") && v.contains "transform" then
    let parts := (split v ',').flatMap fun t =>
      if t.startsWith "transform" then ((prefs o "transform" "").map (· ++ t)) ++ [t] else [t]
    v := String.intercalate (comma o) parts
  return flexLegacy o k v ++ ((prefs o k v).map (vendorPair · k v)) ++ [(k,v)]

def customOrder (g : String) := match g with
  | "background" => bg
  | "font" => fonts
  | "grid" => grid
  | "size" => sizes
  | "transform" => split "transform translate rotate scale"
  | "animation" => split "animation animation-name animation-duration animation-timing-function animation-iteration-count animation-direction animation-play-state animation-delay animation-fill-mode animation-timeline"
  | "transition" => split "transition transition-property transition-duration transition-delay transition-timing-function"
  | "text-decoration" => split "text-decoration text-decoration-line text-decoration-style text-decoration-color text-decoration-thickness"
  | "list-style" => split "list-style list-style-type list-style-image list-style-position"
  | _ => []

def timingTerm (anim : Bool) (v : String) : String := Id.run do
  let mut name := ""
  let mut times := []
  let mut ease := ""
  let mut repeatN := ""
  let mut dir := ""
  let mut fill := ""
  let mut play := ""
  for t in split v do
    let num := (t.toList.headD ' ').isDigit || t.startsWith "."
    if (num || t.startsWith "-") && t.endsWith "s" then times := times ++ [t]
    else if ["ease","linear","ease-out","ease-in","ease-in-out","step-start","step-end"].contains t ||
            t.startsWith "cubic-bezier(" || t.startsWith "steps(" || t.startsWith "linear(" then ease := t
    else if anim && (t == "infinite" || num) then repeatN := t
    else if anim && ["normal","reverse","alternate","alternate-reverse"].contains t then dir := t
    else if anim && ["none","backwards","forwards","both"].contains t then fill := t
    else if anim && ["paused","running"].contains t then play := t
    else if name == "" then name := t
    else return v
  let delay := times[1]?.getD "0s"
  let dur := times.headD "0s"
  let head := if anim then "" else if name == "" then "all" else name
  if anim && name == "" then return "none"
  return join [head,if dur == "0s" && delay == "0s" then "" else dur,
    if ease == "ease" then "" else ease,if delay == "0s" then "" else delay,
    if repeatN == "1" then "" else repeatN,if dir == "normal" then "" else dir,
    if fill == "none" then "" else fill,if play == "running" then "" else play,
    if anim then name else ""]

def gridDefault (x : String) :=
  if x != "" && !(x.toList.headD ' ').isDigit && !x.startsWith "-" && !x.startsWith "span " then x else "auto"

-- Track start and end lines separately, including defaults inherited
-- from named grid areas.
def gridPlacement (o : Options) (ds : Decls) : Decls := Id.run do
  let mut d := []
  let mut rest := []
  for (p,v) in ds do
    if p == "grid-area" then
      let ns := split v '/'
      let r := ns.headD "auto"
      let c := ns[1]?.getD (gridDefault r)
      d := [("grid-row-start",r),("grid-column-start",c),("grid-row-end",ns[2]?.getD (gridDefault r)),("grid-column-end",ns[3]?.getD (gridDefault c))]
    else if p == "grid-row" || p == "grid-column" then
      let ns := split v '/'
      let x := ns.headD "auto"
      d := put (put d (p ++ "-start") x) (p ++ "-end") (ns[1]?.getD (gridDefault x))
    else if p.startsWith "grid-row-" || p.startsWith "grid-column-" then d := put d p v
    else rest := rest ++ [(p,v)]
  let mut rows := []
  let r := get d "grid-row-start"
  let c := get d "grid-column-start"
  let re := get d "grid-row-end"
  let ce := get d "grid-column-end"
  if d.length == 4 then
    let lines := if ce != gridDefault c then [r,c,re,ce] else if re != gridDefault r then [r,c,re]
      else if c != gridDefault r then [r,c] else [r]
    rows := [("grid-area",String.intercalate (slash o) lines)]
  else
    for (axis,x,y) in [("grid-row",r,re),("grid-column",c,ce)] do
      if x != "" && y != "" then rows := rows ++ [(axis,if y == gridDefault x then x else x ++ slash o ++ y)]
      else if x != "" then rows := rows ++ [(axis ++ "-start",x)]
      else if y != "" then rows := rows ++ [(axis ++ "-end",y)]
  let areas := split (get rest "grid-template-areas")
  let heights := split (get rest "grid-template-rows")
  let cols := get rest "grid-template-columns"
  if !areas.isEmpty && areas.length == heights.length && cols != "" && !cols.contains "repeat(" && areas.all (·.startsWith "\"") then
    let lines := (areas.zip heights).map fun (a,b) => if b == "auto" then a else a ++ sp o ++ b
    let v := String.intercalate (sp o) lines ++ sp o ++ "/" ++ sp o ++ cols
    rest := ("grid-template",v) :: rest.filter (!·.1.startsWith "grid-template")
  return rest ++ rows

def simple (o : Options) (g : String) (ds : Decls) : Decls := Id.run do
  let mut d : Decls := []
  for (p,v) in ds do
    if p == g && !["display","position"].contains p then d := d.filter fun (x,_) => x.startsWith "-"
    if (p == "display" || p == "position") && v.startsWith "-" then
      if o.targets.isEmpty || !ds.any (fun r => !r.2.startsWith "-") then d := d ++ [(p,v)]
      continue
    let v := match p with
      | "transition" | "animation" => String.intercalate (comma o) ((split v ',').map (timingTerm (p == "animation")))
      | "display" => match v with
        | "inline flex" => "inline-flex"
        | "inline grid" => "inline-grid"
        | "inline flow-root" => "inline-block"
        | "block flow" => "block"
        | "inline flow" => "inline"
        | _ => (v.replace "block flex" "flex").replace "block grid" "grid"
      | "font-weight" => if o.mini then (if v == "bold" then "700" else if v == "normal" then "400" else v) else v
      | "background" => if ["none","transparent","#0000"].contains v then if o.mini then "0 0" else "none" else v
      | "background-repeat" => if v == "repeat no-repeat" then "repeat-x" else if v == "no-repeat repeat" then "repeat-y" else short (split v)
      | _ => v
    if p == "display" || p == "position" then d := (d.filter (·.2.startsWith "-")) ++ [(p,v)]
    else d := put d p v
  if g == "display" || g == "position" then return d
  let ks := (vendors.map (· ++ g)) ++ customOrder g
  if g == "container" && d.length == 2 && get d "container-name" != "" then
    let ty := get d "container-type"
    return [("container",get d "container-name" ++ if ty == "normal" then "" else slash o ++ ty)]
  if g == "size" && old o 57 13 41 then
    return (ordered d ks).map fun (p,v) => ((p.replace "inline-size" "width").replace "block-size" "height",v)
  if g == "grid" then
    let parts := gridPlacement o (ds.filter fun (p,_) => p == "grid-area" || p.startsWith "grid-row" || p.startsWith "grid-column")
    let v := gridPlacement o ((ordered d ks).filter fun (p,_) => !(p == "grid-area" || p.startsWith "grid-row" || p.startsWith "grid-column"))
    return v ++ parts
  if g == "transition" && d.length == 4 && get d "transition" == "" && !d.any (·.2.contains ",") then
    let delay := get d "transition-delay"
    let ease := get d "transition-timing-function"
    return [(g,join [get d "transition-property",get d "transition-duration",if ease == "ease" then "" else ease,if delay == "0s" then "" else delay])]
  if g == "font" && d.length == 7 && get d g == "" then
    let pre := (ordered d (split "font-style font-variant-caps font-weight font-stretch")).map Prod.snd
    let h := get d "line-height"
    return [(g,join (pre.filter (fun t => t != "normal" && t != "400") ++ [get d "font-size" ++ (if h == "normal" then "" else slash o ++ h),get d "font-family"]))]
  return ordered d ks ++ d.filter (fun x => !ks.contains x.1)

def finish (o : Options) (g : String) (d : Decls) : Decls :=
  if d.isEmpty then [] else match g with
  | "margin" | "padding" | "scroll-margin" | "scroll-padding" | "inset" => rect o g d
  | "overflow" => pairMerge d g "overflow-x" "overflow-y" (!old o 68 15 61 || get d "overflow-x" == get d "overflow-y" && !(get d "overflow").contains " ")
  | "outline" => outline d
  | "border" => borders o d
  | "flex" => flexible d
  | "align" =>
    (["content","self","items"].flatMap fun k =>
      pairMerge d ("place-" ++ k) ("align-" ++ k) ("justify-" ++ k) (!old o 59 (if k == "content" then 9 else 11) 45)) ++
    pairMerge d "gap" "row-gap" "column-gap" true
  | _ => simple o g d

def important (raw : String) : String × Bool := Id.run do
  if raw.toLower.endsWith "important" then
    let t := trim (raw.dropEnd 9).toString
    if t.endsWith "!" then return (trim (t.dropEnd 1).toString,true)
  return (raw,false)

def unparsed (p v : String) :=
  !p.startsWith "--" && (v.contains "var(" || v.contains "env(" ||
    ["inherit","initial","unset","revert","revert-layer"].contains v ||
    (p == "box-shadow" && v == "none") || (p == "font" && !v.contains " "))

def immediate (d : Decls) (p v : String) :=
  if p.startsWith "--" || ["color","user-select","appearance","filter","backdrop-filter","hyphens","clip-path","perspective","backface-visibility","transform-origin","box-sizing","text-size-adjust"].contains (unpref p)
  then put d p v else d ++ [(p,v)]

-- Keep independent pending families.  Unparsed declarations are barriers:
-- emit the affected family before the fallback instead of merging across it.
def processTier (o : Options) (value : String → String → String) (ds : Decls) : Decls := Id.run do
  let mut out : Decls := []
  let mut pending : List (String × Decls) := []
  for (p,raw) in ds do
    let v := value p raw
    if p == "all" then
      pending := pending.filter fun x => ["direction","unicode-bidi"].contains x.1
      out := out.filter (·.1.startsWith "--") ++ [(p,v)]
      continue
    let k := unpref p
    if p != k && !o.targets.isEmpty && ds.any (·.1 == k) then continue
    let g := if p != k && ["transform","animation","transition","box-shadow"].contains k then k else group p
    let words := split raw
    let badUnit := fun (s : String) => (s.toList.headD '-').isAlpha && !s.contains "(" &&
      !["auto","none","min-content","max-content","fit-content","stretch","contain","available","anchor-center"].contains s.toLower
    let malformed := (["size","margin","padding","inset"].contains g && words.any badUnit) ||
      (p == "display" && !(split "inline flex grid none block inline-block inline-flex inline-grid run-in flow-root list-item contents table inline-table table-row table-cell table-caption table-row-group table-column table-header-group table-footer-group ruby ruby-base ruby-text flow").contains (words.headD "") && !v.startsWith "-")
    let bad := malformed || ((trim raw).isEmpty && p != "background") || unparsed p raw ||
      (p == "background" && raw.startsWith "#" && !(raw.drop 1).toString.toLower.toList.all (fun c => c.isDigit || "abcdef".toList.contains c) && !raw.contains " ")
    if bad && !["background","border","outline","flex","grid","align"].contains g then
      out := out ++ finish o "size" ((pending.lookup "size").getD [])
      pending := pending.filter (·.1 != "size")
    if g == "" then
      out := immediate out p v
      continue
    let prev := (pending.lookup g).getD []
    pending := pending.filter (·.1 != g)
    let barrier := bad || (["margin","padding","inset","size","scroll-margin","scroll-padding"].contains g &&
      prev.any (fun x => logical x.1 != logical p))
    if barrier then out := out ++ finish o g prev
    if bad then out := out ++ [(p,v)]
    else pending := (g,(if barrier then [] else prev) ++ [(p,v)]) :: pending
  for g in groups do
    out := out ++ finish o g ((pending.lookup g).getD [])
  let mut result := out.flatMap fun (p,v) => withPrefixes o p v
  if get result "align-content" != "" && get result "justify-content" != "" then
    let moved := result.filter fun (k,_) => ["-webkit-box-pack","-moz-box-pack","-ms-flex-pack"].contains k
    let rest := result.filter fun x => !moved.contains x
    let idx := rest.findIdx fun (k,_) => k.endsWith "align-content" || k == "-ms-flex-line-pack"
    let idx := if (get rest "-ms-flex-line-pack") != "" then idx+1 else idx
    result := rest.take idx ++ moved ++ rest.drop idx
  return result

def process (o : Options) (value : String → String → String) (ds : Decls) : Decls :=
  let parts := ds.map fun (p,v) =>
    let (w,i) := important v
    (i,p,w)
  let (strong,normal) := parts.partition Prod.fst
  processTier o value (normal.map Prod.snd) ++
    (processTier o value (strong.map Prod.snd)).map (fun (k,v) => (k,v ++ sp o ++ "!important"))

end Css.Decl
