import Scc.Types
import Scc.FmtNum
namespace Scc.FmtCost

open Scc.Types Scc.FmtNum

def optionF (cfg : Config) (s : String) (d : Float) : Float :=
  (parse? (cfg.get s)).getD d

structure Coeff where
  name : String
  a : Float
  b : Float
  c : Float
  d : Float
  deriving Inhabited

def coefficients (cfg : Config) : Coeff :=
  let name := cfg.get "cocomo-project-type" "organic"
  let organic : Coeff := ⟨"organic",2.4,1.05,2.5,0.38⟩
  match name with
  | "semi-detached" => ⟨name,3,1.12,2.5,0.35⟩
  | "embedded" => ⟨name,3.6,1.20,2.5,0.32⟩
  | _ =>
    match name.splitOn "," with
    | [_,a,b,c,d] =>
      match parse? a, parse? b, parse? c, parse? d with
      | some a, some b, some c, some d => ⟨name,a,b,c,d⟩
      | _,_,_,_ => organic
    | _ => organic

/-- Correctly rounded multiply-add for finite operands, independent of host FMA settings. -/
def mulAdd (a b c : Float) : Float :=
  let x := parts a
  let y := parts b
  let z := parts c
  let prod : Int := (x.mantissa*x.up*y.mantissa*y.up*z.down : Nat)
  let add : Int := (z.mantissa*z.up*x.down*y.down : Nat)
  let top := (if x.neg != y.neg then -prod else prod) + (if z.neg then -add else add)
  let v := fromRatio top.natAbs (x.down*y.down*z.down)
  if top < 0 then -v else v

private def log2Hi : Float := 0.6931471803691238
private def log2Lo : Float := 1.9082149292705877e-10

/-- Reduce into [1/sqrt(2), sqrt(2)). Evaluate log(1+f) with an odd atanh series. -/
def reduceLog (x : Float) : Float :=
  let p := parts x
  if p.neg || p.expField == 0 || p.expField == 2047 then Float.log x else
  let m := Float.ofBits ((1021 * 2^52 + p.mantissa).toUInt64)
  let k := natF p.expField - 1022
  let (k,m) := if m < 0.7071067811865476 then (k-1, 2*m) else (k,m)
  let f := m - 1
  let h := f*f*0.5
  let s := f/(2+f)
  let z := s*s
  let tail := ([27,25,23,21,19,17,15,13,11,9,7,5,3] : List Nat).foldl
    (fun acc i => 2 / natF i + z * acc) (0 : Float)
  k*log2Hi - ((h - (s*(h+z*tail) + k*log2Lo))-f)

/-- expm1 after binary range reduction. Double the argument four times before rescaling. -/
def reduceExp (x : Float) : Float :=
  if (parts x).expField == 2047 || x < -700 || x > 700 then Float.exp x else
  let k := Float.floor (x * 1.4426950408889634 + 0.5)
  let r := ((x - k*log2Hi) - k*log2Lo) / 16
  let coeff := ([5040,720,120,24,6,2,1] : List Nat).foldl
    (fun acc d => mulAdd r acc (1 / natF d)) ((1 : Float) / 40320)
  let v := coeff*r
  let v := v*(2+v)
  let v := v*(2+v)
  let v := v*(2+v)
  let e : Int := if k < 0 then -((-k).toUInt64.toNat : Int) else k.toUInt64.toNat
  mulAdd v (2+v) 1 * fromRatio (powAt 2 e) (powAt 2 (-e))

private def intPower (x acc : Float) (i : Nat) : Nat → Float
  | 0 => acc
  | steps+1 =>
    let acc := if i % 2 == 1 then acc*x else acc
    if i < 2 then acc else intPower (x*x) acc (i/2) steps

/-- Combine a binary integer power and a range-reduced fractional power. -/
def power (x y : Float) : Float :=
  if x <= 0 || y.abs > 65536 || (parts y).expField == 2047 || (parts x).expField == 2047 then Float.pow x y
  else if y.abs == 0.5 then (if y < 0 then 1 / Float.sqrt x else Float.sqrt x) else
  let i := Float.floor y.abs
  let i := if y.abs-i > 0.5 then i+1 else i
  let f := y.abs-i
  let a := if f == 0 then 1 else reduceExp (f * reduceLog x)
  let j := i.toUInt64.toNat
  let result := intPower x a j (j.log2+1)
  if y < 0 then 1/result else result

structure Cocomo where
  name : String
  cost : Float
  schedule : Float
  people : Float
  deriving Inhabited

def cocomo (cfg : Config) (code : Nat) : Cocomo :=
  let m := coefficients cfg
  let kloc := natF code / 1000
  let pm := m.a * power kloc m.b * optionF cfg "eaf" 1
  let months := m.c * power pm m.d
  let wage := ((cfg.get "avg-wage").toInt?.getD 56286).tdiv 12
  let salary := if wage < 0 then -natF wage.natAbs else natF wage.natAbs
  ⟨m.name, pm * salary * optionF cfg "overhead" 2.4,
    months, if months == 0 then 0 else pm / months⟩

structure LParams where
  output : Float := 10
  input : Float := 20
  difficulty : Float := 5
  baseCycles : Float := 1.5
  extraCycles : Float := 2
  deriving Inhabited

def lparams (cfg : Config) : LParams :=
  match ((cfg.get "locomo-config").splitOn ",").map (·.trimAscii.toString) with
  | [a,b,c,d,e] =>
    match parse? a, parse? b, parse? c, parse? d, parse? e with
    | some a, some b, some c, some d, some e => ⟨a,b,c,d,e⟩
    | _,_,_,_,_ => {}
  | _ => {}

structure Price where
  name : String := "medium"
  input : Float := 3
  output : Float := 15
  tps : Float := 50
  deriving Inhabited

def price (cfg : Config) : Price :=
  match (cfg.get "locomo-preset").toLower with
  | "large" => ⟨"large",10,30,30⟩
  | "small" => ⟨"small",0.5,2,100⟩
  | "local" => ⟨"local",0,0,15⟩
  | _ => {}

structure Locomo where
  cost : Float
  input : Float
  output : Float
  generation : Float
  review : Float
  preset : String
  multiplier : Float
  cycles : Float
  deriving Inhabited

def locomo (cfg : Config) (code complexity : Nat) : Locomo :=
  let p := lparams cfg
  let model := price cfg
  let lines := natF code
  let root := if code == 0 then 0 else Float.sqrt (natF complexity / lines)
  let cc := optionF cfg "locomo-cycles" 0
  let cycles := if cc > 0 then cc else p.baseCycles + p.extraCycles * root
  let mult := (1 + p.difficulty * root) * cycles
  let input := lines * p.input * (1 + p.difficulty * root) * cycles
  let output := lines * p.output * cycles
  let cost := input / 1000000 * optionF cfg "locomo-input-price" model.input +
    output / 1000000 * optionF cfg "locomo-output-price" model.output
  let tps := optionF cfg "locomo-tps" model.tps
  let secs := output / (if tps > 0 then tps else model.tps)
  let review := lines * optionF cfg "locomo-review" 0.01 / 60
  ⟨cost,input,output,secs,review,model.name,mult,cycles⟩

def grouped (f : Float) (digits : Nat) : String :=
  match (fixed f digits).splitOn "." with
  | [a,b] => commas a ++ "." ++ b
  | [a] => commas a
  | _ => fixed f digits

def wholeCost (f : Float) : String :=
  if (parts f).expField == 2047 || f >= 9223372036854775808.0 || f < -9223372036854775808.0 then
    "-9,223,372,036,854,775,808"
  else if f.abs < 1 then "0" else grouped (if f < 0 then Float.ceil f else Float.floor f) 0

def cocoText (cfg : Config) (m : Cocomo) : List String :=
  let name := " (" ++ m.name ++ ") "
  ["Estimated Cost to Develop" ++ name ++ cfg.get "currency-symbol" "$" ++ wholeCost m.cost,
   "Estimated Schedule Effort" ++ name ++ grouped m.schedule 2 ++ " months",
   "Estimated People Required" ++ name ++ grouped m.people 2]

def generationTime (secs : Float) : String :=
  if secs >= 86400 then grouped (secs / 86400) 1 ++ " days"
  else if secs >= 3600 then grouped (secs / 3600) 1 ++ " hours"
  else grouped (secs / 60) 1 ++ " minutes"

def locoText (cfg : Config) (l : Locomo) : List String :=
  ["LOCOMO LLM Cost Estimate (" ++ l.preset ++ ")",
   "  Tokens Required (in/out) " ++ grouped (l.input / 1000000) 1 ++ "M / " ++ grouped (l.output / 1000000) 1 ++ "M",
   "  Cost to Generate " ++ cfg.get "currency-symbol" "$" ++ grouped l.cost 0,
   "  Estimated Cycles " ++ grouped l.cycles 1,
   "  Generation Time (serial) " ++ generationTime l.generation,
   "  Human Review Time " ++ grouped l.review 1 ++ " hours",
   "  Disclaimer: rough ballpark for regenerating code using a LLM.",
   "  Does not account for context reuse, test generation, or heavy debugging."]

end Scc.FmtCost

