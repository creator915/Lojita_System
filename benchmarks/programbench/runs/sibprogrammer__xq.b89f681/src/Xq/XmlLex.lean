import Xq.Types
import Xq.Scan
namespace Xq.XmlLex
open Xq.Types Xq.Scan

def xmlLine (a : Chars) (i : Nat) := (a.extract 0 i).foldl (fun n c => if c == '\n' then n+1 else n) 1

def syntaxMsg (n : Nat) (s : String) := "XML syntax error on line " ++ toString n ++ ": " ++ s

def bad (a : Chars) (i : Nat) (s : String) : Except String α := .error (syntaxMsg (xmlLine a i) s)

def eof (a : Chars) : Except String α := bad a a.size "unexpected EOF"

def nstart (c : Char) : Bool := c.isAlpha || c == ':' || c == '_' || c.toNat >= 128
def nchar (c : Char) := nstart c || c.isDigit || c == '-' || c == '.'

def xpfx (name : String) : String :=
  match name.splitOn ":" with
  | [p,n] => if n == "" then "" else p
  | _ => ""

def xlocal (name : String) := if xpfx name == "" then name else localName name

private def member (cuts : Array Nat) (n : Nat) : Bool := Id.run do
  let mut i := 0
  let mut j := cuts.size
  for _ in [:cuts.size.log2+1] do
    let m := (i+j)/2
    if m < j && cuts[m]?.getD 0 <= n then i := m+1 else j := m
  return i % 2 == 1

private def letters : Array Nat := #[192,215,216,247,248,706,710,722,736,741,748,749,750,751,880,885,886,888,890,894,895,896,902,903,904,907,908,909,910,930,931,1014,1015,1154,1162,1328,1329,1367,1369,1370,1376,1417,1488,1515,1519,1523,1568,1611,1646,1648,1649,1748,1749,1750,1765,1767,1774,1776,1786,1789,1791,1792,1808,1809,1810,1840,1869,1958,1969,1970,1994,2027,2036,2038,2042,2043,2048,2070,2074,2075,2084,2085,2088,2089,2112,2137,2144,2155,2160,2184,2185,2192,2208,2250,2308,2362,2365,2366,2384,2385,2392,2402,2417,2433,2437,2445,2447,2449,2451,2473,2474,2481,2482,2483,2486,2490,2493,2494,2510,2511,2524,2526,2527,2530,2544,2546,2556,2557,2565,2571,2575,2577,2579,2601,2602,2609,2610,2612,2613,2615,2616,2618,2649,2653,2654,2655,2674,2677,2693,2702,2703,2706,2707,2729,2730,2737,2738,2740,2741,2746,2749,2750,2768,2769,2784,2786,2809,2810,2821,2829,2831,2833,2835,2857,2858,2865,2866,2868,2869,2874,2877,2878,2908,2910,2911,2914,2929,2930,2947,2948,2949,2955,2958,2961,2962,2966,2969,2971,2972,2973,2974,2976,2979,2981,2984,2987,2990,3002,3024,3025,3077,3085,3086,3089,3090,3113,3114,3130,3133,3134,3160,3163,3164,3166,3168,3170,3200,3201,3205,3213,3214,3217,3218,3241,3242,3252,3253,3258,3261,3262,3292,3295,3296,3298,3313,3315,3332,3341,3342,3345,3346,3387,3389,3390,3406,3407,3412,3415,3423,3426,3450,3456,3461,3479,3482,3506,3507,3516,3517,3518,3520,3527,3585,3633,3634,3636,3648,3655,3713,3715,3716,3717,3718,3723,3724,3748,3749,3750,3751,3761,3762,3764,3773,3774,3776,3781,3782,3783,3804,3808,3840,3841,3904,3912,3913,3949,3976,3981,4096,4139,4159,4160,4176,4182,4186,4190,4193,4194,4197,4199,4206,4209,4213,4226,4238,4239,4256,4294,4295,4296,4301,4302,4304,4347,4348,4681,4682,4686,4688,4695,4696,4697,4698,4702,4704,4745,4746,4750,4752,4785,4786,4790,4792,4799,4800,4801,4802,4806,4808,4823,4824,4881,4882,4886,4888,4955,4992,5008,5024,5110,5112,5118,5121,5741,5743,5760,5761,5787,5792,5867,5873,5881,5888,5906,5919,5938,5952,5970,5984,5997,5998,6001,6016,6068,6103,6104,6108,6109,6176,6265,6272,6277,6279,6313,6314,6315,6320,6390,6400,6431,6480,6510,6512,6517,6528,6572,6576,6602,6656,6679,6688,6741,6823,6824,6917,6964,6981,6989,7043,7073,7086,7088,7098,7142,7168,7204,7245,7248,7258,7294,7296,7307,7312,7355,7357,7360,7401,7405,7406,7412,7413,7415,7418,7419,7424,7616,7680,7958,7960,7966,7968,8006,8008,8014,8016,8024,8025,8026,8027,8028,8029,8030,8031,8062,8064,8117,8118,8125,8126,8127,8130,8133,8134,8141,8144,8148,8150,8156,8160,8173,8178,8181,8182,8189,8305,8306,8319,8320,8336,8349,8450,8451,8455,8456,8458,8468,8469,8470,8473,8478,8484,8485,8486,8487,8488,8489,8490,8494,8495,8506,8508,8512,8517,8522,8526,8527,8579,8581,11264,11493,11499,11503,11506,11508,11520,11558,11559,11560,11565,11566,11568,11624,11631,11632,11648,11671,11680,11687,11688,11695,11696,11703,11704,11711,11712,11719,11720,11727,11728,11735,11736,11743,11823,11824,12293,12296,12321,12330,12337,12342,12347,12349,12353,12439,12445,12448,12449,12539,12540,12544,12549,12592,12593,12687,19968,40870,44032,55204]

private def marks : Array Nat := #[183,184,720,722,768,880,903,904,1155,1162,1425,1470,1471,1472,1473,1475,1476,1478,1479,1480,1552,1563,1600,1601,1611,1642,1648,1649,1750,1757,1759,1765,1767,1769,1770,1774,1776,1786,1809,1810,1840,1867,1958,1969,1984,1994,2027,2036,2045,2046,2070,2074,2075,2084,2085,2088,2089,2094,2137,2140,2199,2208,2250,2274,2275,2308,2362,2365,2366,2384,2385,2392,2402,2404,2406,2416,2433,2436,2492,2493,2494,2501,2503,2505,2507,2510,2519,2520,2530,2532,2534,2544,2558,2559,2561,2564,2620,2621,2622,2627,2631,2633,2635,2638,2641,2642,2662,2674,2677,2678,2689,2692,2748,2749,2750,2758,2759,2762,2763,2766,2786,2788,2790,2800,2810,2816,2817,2820,2876,2877,2878,2885,2887,2889,2891,2894,2901,2904,2914,2916,2918,2928,2946,2947,3006,3011,3014,3017,3018,3022,3031,3032,3046,3056,3072,3077,3132,3133,3134,3141,3142,3145,3146,3150,3157,3159,3170,3172,3174,3184,3201,3204,3260,3261,3262,3269,3270,3273,3274,3278,3285,3287,3298,3300,3302,3312,3315,3316,3328,3332,3387,3389,3390,3397,3398,3401,3402,3406,3415,3416,3426,3428,3430,3440,3457,3460,3530,3531,3535,3541,3542,3543,3544,3552,3558,3568,3570,3572,3633,3634,3636,3643,3654,3663,3664,3674,3761,3762,3764,3773,3782,3783,3784,3791,3792,3802,3864,3866,3872,3882,3893,3894,3895,3896,3897,3898,3902,3904,3953,3973,3974,3976,3981,3992,3993,4029,4038,4039,4139,4159,4160,4170,4182,4186,4190,4193,4194,4197,4199,4206,4209,4213,4226,4238,4239,4254,4957,4960,5906,5910,5938,5941,5970,5972,6002,6004,6068,6100,6109,6110,6112,6122,6155,6158,6159,6170,6277,6279,6313,6314,6432,6444,6448,6460,6470,6480,6608,6618,6679,6684,6741,6751,6752,6781,6783,6794,6800,6810,6832,6878,6880,6892,6912,6917,6964,6981,6992,7002,7019,7028,7040,7043,7073,7086,7088,7098,7142,7156,7204,7224,7232,7242,7248,7258,7376,7379,7380,7401,7405,7406,7412,7413,7415,7418,7616,7680,8400,8433,11503,11506,11647,11648,11744,11776,12293,12294,12330,12336,12337,12342,12441,12443,12445,12447,12540,12543]

private def validName (s : String) := match s.toList with
  | [] => false
  | c :: more =>
    (if c.toNat < 128 then nstart c else member letters c.toNat) &&
    more.all (fun d => d.toNat < 128 || member letters d.toNat || member marks d.toNat)

def readName (a : Chars) (i : Nat) (msg : String) : Except String (String × Nat) :=
  if i >= a.size then eof a else
    let j := span a i nchar
    let name := slice a i j
    if j == i || (name.splitOn ":").length > 2 then bad a j msg
    else if !validName name then bad a j ("invalid XML name: " ++ name)
    else .ok (name,j)

def legal (n : Nat) := n == 9 || n == 10 || n == 13 || (n >= 32 && n <= 0xd7ff) ||
    (n >= 0xe000 && n <= 0xfffd) || (n >= 0x10000 && n <= 0x10ffff)

def named (s : String) : Option Char :=
  match s with
  | "lt" => some '<' | "gt" => some '>' | "amp" => some '&'
  | "apos" => some '\'' | "quot" => some '"' | _ => none

def entity (a : Chars) (i bound : Nat) (strict : Bool) : Except String (String × Nat) :=
  let isNum := atC a (i+1) == '#'
  let isHex := isNum && atC a (i+2) == 'x'
  let beg := if isHex then i+3 else if isNum then i+2 else i+1
  let j := min bound (span a beg (if isHex then fun c => (hexVal c).isSome else if isNum then Char.isDigit else nchar))
  let semi := j < bound && atC a j == ';'
  let k := if semi then j+1 else j
  let val := slice a beg j
  let char? := if isNum then
    let v := val.toList.foldl (fun n c => min 0x110001 (n * (if isHex then 16 else 10) + (hexVal c).getD 0)) 0
    if val.isEmpty || v > 0x10ffff then none else some (if v >= 0xd800 && v < 0xe000 then '�' else Char.ofNat v)
    else named val
  match semi, char? with
  | true, some c => if legal c.toNat then .ok (String.singleton c,k) else
      bad a bound ("illegal character code U+" ++ hexStr c.toNat)
  | _,_ =>
    if strict then bad a j ("invalid character entity " ++ slice a i k ++ (if semi then "" else " (no semicolon)"))
    else .ok (slice a i k,k)

def decode (a : Chars) (startPos bound : Nat) (strict : Bool) (quoted : Bool) : Except String String :=
  let rec loop : Nat → Nat → String → Except String String
    | 0, _, acc => .ok acc
    | fuel+1, i, acc =>
      if i >= bound then .ok acc else
        let c := atC a i
        if c == '&' then do
          let (v,j) ← entity a i bound strict
          loop fuel j (acc ++ v)
        else if c == '\r' then loop fuel (if atC a (i+1) == '\n' && i+1 < bound then i+2 else i+1) (acc.push '\n')
        else if quoted && c == '<' then bad a i "unescaped < inside quoted string"
        else if !quoted && c == ']' && i+2 < bound && has a i "]]>" then bad a (i+3) "unescaped ]]> not in CDATA section"
        else if c.toNat == 0xfdd0 then bad a bound "invalid UTF-8"
        else if !legal c.toNat then bad a bound ("illegal character code U+" ++ hexStr c.toNat)
        else loop fuel (i+1) (acc.push c)
  loop (bound-startPos) startPos ""

def unquoted (c : Char) := c.isAlphanum || c == '_' || c == ':' || c == '-'

def attributes (a : Chars) (pos : Nat) (strict : Bool) : Except String (Attrs × Bool × Nat) :=
  let rec loop : Nat → Nat → Attrs → Except String (Attrs × Bool × Nat)
    | 0, _, _ => eof a
    | fuel+1, p, acc => do
      let i := space a p
      if i >= a.size then eof a else
      let c := atC a i
      if c == '>' then return (acc.reverse,false,i+1)
      if c == '/' then
        if i+1 >= a.size then eof a else
        if atC a (i+1) == '>' then return (acc.reverse,true,i+2) else bad a (i+2) "expected /> in element"
      else
        let (name,j) ← readName a i "expected attribute name in element"
        let k := space a j
        if k >= a.size then eof a else
        if atC a k != '=' then
          if strict then bad a k "attribute name without = in element" else loop fuel k ((name,name)::acc)
        else
          let v := space a (k+1)
          if v >= a.size then eof a else
          let q := atC a v
          if q == '"' || q == '\'' then
            let e := span a (v+1) (· != q)
            let s ← decode a (v+1) e strict true
            if e >= a.size then eof a else loop fuel (e+1) ((name,s)::acc)
          else if strict then bad a (v+1) "unquoted or missing attribute value in element"
          else
            let e := span a v unquoted
            loop fuel e ((name,slice a v e)::acc)
  loop (a.size-pos+1) pos []

def endDecl (a : Chars) (i : Nat) : Except String Nat :=
  let rec loop : Nat → Nat → Option Char → Nat → Except String Nat
    | 0, _, _, _ => eof a
    | f+1, j, q, depth =>
      let c := atC a j
      match q with
      | some quoteC => loop f (j+1) (if c == quoteC then none else some quoteC) depth
      | none =>
        if c == '"' || c == '\'' then loop f (j+1) (some c) depth
        else if c == '<' && has a j "<!--" then
          match findSeq a "-->" (j+4) with
          | some k => loop f (k+3) none depth
          | none => eof a
        else if c == '<' then loop f (j+1) none (depth+1)
        else if c == '>' then if depth == 0 then .ok j else loop f (j+1) none (depth-1)
        else loop f (j+1) none depth
  loop (a.size-i) i none 0

def declText (a : Chars) (i stop : Nat) : String :=
  let rec loop : Nat → Nat → Option Char → String → String
    | 0, _, _, acc => acc
    | f+1, j, q, acc =>
      if j >= stop then acc else
      let c := atC a j
      if let some qc := q then loop f (j+1) (if c == qc then none else q) (acc.push c)
      else if c == '"' || c == '\'' then loop f (j+1) (some c) (acc.push c)
      else if c == '<' && has a j "<!--" then
        let k := (findSeq a "-->" (j+4)).getD stop
        loop f (k+3) none (acc.push ' ')
      else loop f (j+1) none (acc.push c)
  loop (stop-i) i none ""

def pseudoAttr (s name : String) : String := Id.run do
  let a := s.toList.toArray
  let some i := findSeq a name 0 | return ""
  let j := space a (i+name.length)
  if atC a j != '=' then return ""
  let k := space a (j+1)
  let q := atC a k
  if q != '"' && q != '\'' then return ""
  return slice a (k+1) (span a (k+1) (· != q))

def readTok (a : Chars) (p : Nat) (strict : Bool) : Except String (Tok × Nat) := do
  let mk := fun (kind : Kind) (name value : String) (attrs : Attrs) (single : Bool) (endPos : Nat) =>
    (({ kind, name, value, attrs, single, raw := slice a p endPos } : Tok),endPos)
  if atC a p != '<' then
    let e := span a p (· != '<')
    let v ← decode a p e strict false
    return mk .txt "" v [] false e
  let i := p+1
  if i >= a.size then eof a else
  match atC a i with
  | '/' =>
    let (name,j) ← readName a (i+1) "expected element name after </"
    let k := space a j
    if k >= a.size then eof a else
    if atC a k != '>' then bad a k ("invalid characters between </" ++ name ++ " and >") else
    return mk .stop name "" [] false (k+1)
  | '?' =>
    let (name,j) ← readName a (i+1) "expected target name after <?"
    let some k := findSeq a "?>" j | eof a
    let v := slice a (space a j) k
    if name == "xml" then
      let version := pseudoAttr v "version"
      if version != "" && version != "1.0" then
        throw ("xml: unsupported version \"" ++ version ++ "\"; only version 1.0 is supported")
    return mk .pi name v [] false (k+2)
  | '!' =>
    let j := i+1
    if atC a j == '-' then
      if j+1 >= a.size then eof a else
      if atC a (j+1) != '-' then bad a (j+2) "invalid sequence <!- not part of <!--" else
      let some k := findSeq a "--" (j+2) | eof a
      if k+2 >= a.size then eof a else
      if atC a (k+2) != '>' then bad a (k+3) "invalid sequence \"--\" not allowed in comments" else
        return mk .comment "" (slice a (j+2) k) [] false (k+3)
    else if atC a j == '[' then
      if !has a j "[CDATA[" then bad a j "invalid <![ sequence" else
      let some k := findSeq a "]]>" (j+7) | bad a a.size "unexpected EOF in CDATA section"
      let data := slice a (j+7) k
      if let some ch := data.toList.find? (fun c => c.toNat == 0xfdd0 || !legal c.toNat) then
        bad a (k+3) (if ch.toNat == 0xfdd0 then "invalid UTF-8" else "illegal character code U+" ++ hexStr ch.toNat)
      else return mk .cdata "" ((data.replace "\r\n" "\n").replace "\r" "\n") [] false (k+3)
    else
      let k ← endDecl a j
      return mk .directive "" (declText a j k) [] false (k+1)
  | _ =>
    let (name,j) ← readName a i "expected element name after <"
    let (attrs,single,e) ← attributes a j strict
    return mk .start name "" attrs single e

end Xq.XmlLex
