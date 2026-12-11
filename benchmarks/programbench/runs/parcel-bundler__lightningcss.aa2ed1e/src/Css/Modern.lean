import Css.Types
import Css.Value
import Css.Decl
namespace Css.Modern
open Css.Types

structure Vec where
  x : Float
  y : Float
  z : Float
  deriving Inhabited

def each (v : Vec) (f : Float → Float) : Vec := ⟨f v.x,f v.y,f v.z⟩
def sq (x : Float) := x*x
def cube (x : Float) := x*x*x
def root (x : Float) := if x < 0 then -((-x).pow (1/3)) else x.pow (1/3)
def gamma (x : Float) := if x <= 0.0031308 then 12.92*x else 1.055*x.pow (1/2.4) - 0.055
def linear (x : Float) := if x <= 0.04045 then x/12.92 else ((x+0.055)/1.055).pow 2.4
def clip (x : Float) := min 1 (max 0 x)
def polar (v : Vec) : Vec :=
  let h := v.z * 0.017453292519943295
  ⟨v.x,v.y*h.cos,v.y*h.sin⟩

-- XYZ D65 is the interchange space. Keep linear components out of gamut
-- until the final conversion to an actual display space.
def xyzRgb (v : Vec) : Vec :=
  let ⟨x,y,z⟩ := v
  ⟨3.2409699419*x-1.5373831776*y-0.4986107603*z,
   -0.9692436363*x+1.8759675015*y+0.0415550574*z,
   0.0556300797*x-0.2039769589*y+1.0569715142*z⟩

def rgbXyz (v : Vec) : Vec :=
  let ⟨x,y,z⟩ := v
  ⟨0.4123907993*x+0.3575843394*y+0.1804807884*z,
   0.2126390059*x+0.7151686788*y+0.0721923154*z,
   0.0193308187*x+0.1191947798*y+0.9505321522*z⟩

def p3Xyz (v : Vec) : Vec :=
  let ⟨x,y,z⟩ := v
  ⟨0.4865709486*x+0.2656676932*y+0.1982172852*z,
   0.2289745641*x+0.6917385218*y+0.0792869141*z,
   0.0451133818*y+1.0439443689*z⟩

def xyzP3 (v : Vec) : Vec :=
  let ⟨x,y,z⟩ := v
  ⟨2.4934969119*x-0.9313836179*y-0.4027107845*z,
   -0.8294889696*x+1.7626640603*y+0.0236246858*z,
   0.0358458302*x-0.0761723893*y+0.956884524*z⟩

def xyzLab (v : Vec) : Vec :=
  let ⟨x,y,z⟩ := v
  let f := fun (t : Float) => if t > 0.008856452 then root t else (903.2962963*t+16)/116
  let a := f ((1.04792982084*x+0.02294679334*y-0.05019222954*z)*0.3585/0.3457)
  let b := f (0.02962781569*x+0.99043448457*y-0.01707382503*z)
  let c := f ((-0.00924305815*x+0.0150551449*y+0.75187428996*z)*0.3585/0.2958)
  ⟨116*b-16,500*(a-b),200*(b-c)⟩

def labXyz (v : Vec) : Vec :=
  let f := fun (t : Float) => if t > 6/29 then cube t else (116*t-16)/903.2962963
  let fy := (v.x+16)/116
  let a := f (fy + v.y/500)*0.3457/0.3585
  let b := f fy
  let c := f (fy - v.z/200)*0.2958/0.3585
  ⟨0.9554734527*a-0.0230985369*b+0.0632593087*c,
   -0.028369707*a+1.009995458*b+0.021041399*c,
   0.012314002*a-0.020507696*b+1.3303659366*c⟩

def okXyz (v : Vec) : Vec :=
  let ⟨l,a,b⟩ := v
  let p := cube (l+0.39633777738*a+0.21580375731*b)
  let q := cube (l-0.10556134582*a-0.06385417283*b)
  let r := cube (l-0.08948417753*a-1.29148554802*b)
  ⟨1.22687987337*p-0.55781499656*q+0.28139105018*r,
   -0.04057576262*p+1.1122868294*q-0.07171106666*r,
   -0.07637294975*p-0.42149332396*q+1.58692402443*r⟩

def rgbOk (v : Vec) : Vec :=
  let ⟨r,g,b⟩ := v
  let p := root (0.4122214708*r+0.5363325363*g+0.0514459929*b)
  let q := root (0.2119034982*r+0.6806995451*g+0.1073969566*b)
  let t := root (0.0883024619*r+0.2817188376*g+0.6299787005*b)
  ⟨0.2104542553*p+0.793617785*q-0.0040720468*t,
   1.9779984951*p-2.428592205*q+0.4505937099*t,
   0.0259040371*p+0.7827717662*q-0.808675766*t⟩

def inside (v : Vec) : Bool :=
  [v.x,v.y,v.z].all fun x => x >= -0.000001 && x <= 1.000001

def gamut (rgb : Vec) : Vec := Id.run do
  if inside rgb then return each rgb clip
  let ok := rgbOk rgb
  if ok.x <= 0 then return ⟨0,0,0⟩
  if ok.x >= 1 then return ⟨1,1,1⟩
  let mut lo := 0.0
  let mut hi := 1.0
  let mut v := rgb
  for _ in [:20] do
    let factor := (lo+hi)/2
    let candidate : Vec := ⟨ok.x,ok.y*factor,ok.z*factor⟩
    v := xyzRgb (okXyz candidate)
    if inside v then lo := factor
    else
      let limited := each v clip
      let b := rgbOk limited
      if sq (candidate.x-b.x) + sq (candidate.y-b.y) + sq (candidate.z-b.z) < 0.0004 then return limited
      hi := factor
  return each v clip

def float (x : Int) := (if x < 0 then -1 else 1) * x.natAbs.toUInt64.toFloat
def number (s : String) : Option Float := do
  let v ← Css.Value.parse s
  return float (Css.Value.pct v) / 1000000

def fmt (x : Float) : String := Id.run do
  if x.abs < 0.00000005 then return "0"
  let neg := if x < 0 then "-" else ""
  let mut places := 5
  let mut v := x.abs
  if v >= 100 then places := 3
  else if v >= 10 then places := 4
  else
    for _ in [:6] do
      if v >= 1 then break
      places := places+1
      v := v*10
  let scale := (10:Nat)^places
  let n := (x.abs*scale.toUInt64.toFloat+0.5).toUInt64.toNat
  let f := (((toString (n%scale + scale)).drop 1).dropEndWhile (· == '0')).toString
  if f == "" then return neg ++ toString (n/scale)
  return neg ++ (if n < scale then "" else toString (n/scale)) ++ "." ++ f

def labText (o : Options) (v : Vec) (alpha : String) :=
  "lab(" ++ fmt v.x ++ "% " ++ fmt v.y ++ " " ++ fmt v.z ++ (if alpha == "" then "" else Css.Value.slash o ++ alpha) ++ ")"

def rgbText (o : Options) (v : Vec) (alpha : String) : String :=
  let a := (number alpha).getD 1
  let c := each (gamut (xyzRgb v)) gamma
  Css.Value.paint o ([c.x,c.y,c.z,a].map (fun x => Int.ofNat (x*255+0.500001).toUInt64.toNat))

def p3Text (o : Options) (v : Vec) (alpha : String) :=
  let c := each (xyzP3 v) gamma
  "color(display-p3 " ++ fmt c.x ++ " " ++ fmt c.y ++ " " ++ fmt c.z ++
    (if alpha == "" then "" else Css.Value.slash o ++ alpha) ++ ")"

def rgbVec (t : String) : Option Vec := do
  let [r,g,b,_] ← Css.Value.rgb? t | none
  return ⟨float r/255,float g/255,float b/255⟩

def polarize (v : Vec) : Vec :=
  let h := v.z.atan2 v.y * 57.295779513
  ⟨v.x,(sq v.y+sq v.z).sqrt,if h < 0 then h+360 else h⟩

def toHsl (v : Vec) : Vec :=
  let high := max (max v.x v.y) v.z
  let low := min (min v.x v.y) v.z
  let l := (high+low)/2
  let d := high-low
  if d == 0 then ⟨l,0,0⟩ else
    let h := if high == v.x then (v.y-v.z)/d else if high == v.y then 2+(v.z-v.x)/d else 4+(v.x-v.y)/d
    ⟨l,d/(1-(2*l-1).abs),60*(if h < 0 then h+6 else h)⟩

def mix (o : Options) (s : String) : Option String := do
  let [["in",mode],a,b] := Css.Value.groups (Css.Value.toks ((s.drop 10).dropEnd 1).toString) | none
  let amount := fun (xs : List String) => number (xs[1]?.getD "")
  let wa := (amount a).getD (1-(amount b).getD 0.5)
  let wb := (amount b).getD (1-wa)
  let blend := fun (p q : Float) => (p*wa+q*wb)/(wa+wb)
  let cv := fun (r : Vec) =>
    let v := each r linear
    match mode with
    | "hsl" => toHsl r
    | "oklab" => rgbOk v
    | "oklch" => polarize (rgbOk v)
    | "lab" => xyzLab (rgbXyz v)
    | "lch" => polarize (xyzLab (rgbXyz v))
    | _ => v
  let u : Vec := cv (← rgbVec (a.headD ""))
  let v : Vec := cv (← rgbVec (b.headD ""))
  let l := blend u.x v.x
  let y := blend u.y v.y
  let mut z : Float := blend u.z v.z
  if mode.endsWith "lch" || mode == "hsl" then
    if u.y < 0.000001 then z := v.z
    else if v.y < 0.000001 then z := u.z
    else if u.z-v.z > 180 then z := blend u.z (v.z+360)
    else if v.z-u.z > 180 then z := blend (u.z+360) v.z
    if z >= 360 then z := z-360
  if mode == "hsl" then
    let rgba ← Css.Value.channels "hsl" [fmt z,fmt y,fmt l]
    return Css.Value.paint o rgba
  if mode == "srgb-linear" then return "color(srgb-linear " ++ fmt l ++ " " ++ fmt y ++ " " ++ fmt z ++ ")"
  if !["oklab","oklch","lab","lch"].contains mode then return ← none
  return mode ++ "(" ++ fmt (if mode.startsWith "ok" then l*100 else l) ++ "% " ++ fmt y ++ " " ++ fmt z ++ ")"

def wide (s : String) := ["color(","oklab(","oklch(","lab(","lch("].any (s.startsWith ·)

def fallback (o : Options) (s : String) : Option (List String) := do
  if o.targets.isEmpty || !wide s then return ← none
  let mode := (s.splitOn "(").headD ""
  let tail := ((s.drop (mode.length+1)).dropEnd 1).toString
  let tokens := Css.Value.toks tail
  let space := if mode == "color" then tokens.headD "" else mode
  let cs := if mode == "color" then tokens.drop 1 else tokens
  let x :: y :: z :: rest := cs | none
  let al := rest[1]?.getD ""
  let v : Vec := ⟨← number x,← number y,← number z⟩
  let xyz ← match space with
    | "oklab" => some (okXyz v)
    | "oklch" => some (okXyz (polar v))
    | "lab" => some (labXyz {v with x := v.x * 100})
    | "lch" => some (labXyz (polar {v with x := v.x * 100}))
    | "display-p3" => some (p3Xyz (each v linear))
    | "srgb-linear" => some (rgbXyz v)
    | "srgb" => some (rgbXyz (each v linear))
    | "xyz" | "xyz-d65" => some v
    | _ => none
  let old := Css.Decl.old o 111 15 113 || o.query == "defaults"
  let isOk := mode.startsWith "ok"
  let apple := o.targets.all (fun (b,n) => (b == "safari" || b == "ios_saf") && n >= 10)
  if mode == "color" then
    if apple || (!old && space != "display-p3") then return ← none
    return [rgbText o xyz al,s]
  let text := if isOk && (old || Css.Decl.old o 111 16 113) then labText o (xyzLab xyz) al else s
  if old then return [if apple then p3Text o xyz al else rgbText o xyz al,text]
  return [text]

def process (o : Options) (p value : String) : Decls := Id.run do
  if !(value.contains "lab(" || value.contains "lch(" || value.contains "color(" || value.contains "color-mix(") ||
     p.startsWith "--" then return [(p,value)]
  let mut full := value
  let mut backup := value
  let mut need := false
  for word in Css.Value.toks value do
    let color := if word.startsWith "color-mix(" then (mix o word).getD word else word
    let list := (fallback o color).getD [color]
    need := need || list.length > 1
    full := full.replace word (list.getLast?.getD color)
    backup := backup.replace word (list.headD color)
  return if need then [(p,backup),(p,full)] else [(p,full)]

end Css.Modern
