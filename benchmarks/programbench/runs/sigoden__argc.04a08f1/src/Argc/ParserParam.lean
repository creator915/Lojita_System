import Argc.Types
namespace Argc.ParserParam

open Argc.Types

def trim (s : String) : String := s.trimAscii.toString

-- The annotation grammar uses horizontal ASCII separators. Prose and
-- metadata values are trimmed as Unicode text after tokenization.
def hspace (c : Char) := c == ' ' || c == '\t'

private def textSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

def trimText (s : String) := String.ofList (((s.toList.dropWhile textSpace).reverse.dropWhile textSpace).reverse)

def unspace (cs : List Char) := cs.dropWhile hspace

def firstWord (cs : List Char) : String × List Char :=
  (String.ofList (cs.takeWhile (fun c => !hspace c)), unspace (cs.dropWhile (fun c => !hspace c)))

def nameChar (c : Char) := c.isAlphanum || "-._:@".toList.contains c

def fnChar (c : Char) := !hspace c && c != '\n' && !"\"$&'();<>[\\]`{|}".toList.contains c

def envName (s : String) := match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun x => x.isAlphanum || x == '_')

private def signed (k : Kind) := k == .flag || k == .option

private def isShort (c : Char) := c.isAlphanum || "!#$%*+,./:=?@[]^_{}~".toList.contains c

-- Non-ASCII notations use Unicode full uppercase (including expansions such
-- as ß to SS). Sorted runs are (first, last, stride, mappedFirst); lookups
-- use binary search. The name grammar itself remains ASCII.
private abbrev CaseRun := Nat × Nat × Nat × Nat

private def noteCaps : Array CaseRun :=
  #[(192,214,1,192), (216,222,1,216), (256,310,2,256), (313,327,2,313),
    (330,376,2,330), (377,381,2,377), (385,386,1,385), (388,390,2,388),
    (391,393,2,391), (394,395,1,394), (398,401,1,398), (403,404,1,403),
    (406,408,1,406), (412,413,1,412), (415,416,1,415), (418,422,2,418),
    (423,425,2,423), (428,430,2,428), (431,433,2,431), (434,435,1,434),
    (437,439,2,437), (440,440,1,440), (444,444,1,444), (452,461,3,452),
    (463,475,2,463), (478,494,2,478), (497,500,3,497), (502,504,1,502),
    (506,562,2,506), (570,571,1,570), (573,574,1,573), (577,579,2,577),
    (580,582,1,580), (584,590,2,584), (880,882,2,880), (886,886,1,886),
    (895,895,1,895), (902,904,2,902), (905,906,1,905), (908,910,2,908),
    (911,913,2,911), (914,929,1,914), (931,939,1,931), (975,978,3,975),
    (979,980,1,979), (984,1006,2,984), (1012,1015,3,1012), (1017,1018,1,1017),
    (1021,1071,1,1021), (1120,1152,2,1120), (1162,1216,2,1162), (1217,1229,2,1217),
    (1232,1326,2,1232), (1329,1366,1,1329), (4256,4293,1,4256), (4295,4295,1,4295),
    (4301,4301,1,4301), (5024,5109,1,5024), (7305,7305,1,7305), (7312,7354,1,7312),
    (7357,7359,1,7357), (7680,7828,2,7680), (7838,7934,2,7838), (7944,7951,1,7944),
    (7960,7965,1,7960), (7976,7983,1,7976), (7992,7999,1,7992), (8008,8013,1,8008),
    (8025,8031,2,8025), (8040,8047,1,8040), (8120,8123,1,8120), (8136,8139,1,8136),
    (8152,8155,1,8152), (8168,8172,1,8168), (8184,8187,1,8184), (8450,8450,1,8450),
    (8455,8455,1,8455), (8459,8461,1,8459), (8464,8466,1,8464), (8469,8469,1,8469),
    (8473,8477,1,8473), (8484,8490,2,8484), (8491,8493,1,8491), (8496,8499,1,8496),
    (8510,8511,1,8510), (8517,8517,1,8517), (8544,8559,1,8544), (8579,8579,1,8579),
    (9398,9423,1,9398), (11264,11311,1,11264), (11360,11362,2,11360), (11363,11364,1,11363),
    (11367,11373,2,11367), (11374,11376,1,11374), (11378,11381,3,11378), (11390,11392,1,11390),
    (11394,11490,2,11394), (11499,11501,2,11499), (11506,11506,1,11506), (42560,42604,2,42560),
    (42624,42650,2,42624), (42786,42798,2,42786), (42802,42862,2,42802), (42873,42877,2,42873),
    (42878,42886,2,42878), (42891,42893,2,42891), (42896,42898,2,42896), (42902,42922,2,42902),
    (42923,42926,1,42923), (42928,42932,1,42928), (42934,42948,2,42934), (42949,42951,1,42949),
    (42953,42955,2,42953), (42956,42972,2,42956), (42997,42997,1,42997), (65313,65338,1,65313),
    (66560,66599,1,66560), (66736,66771,1,66736), (66928,66938,1,66928), (66940,66954,1,66940),
    (66956,66962,1,66956), (66964,66965,1,66964), (68736,68786,1,68736), (68944,68965,1,68944),
    (71840,71871,1,71840), (93760,93791,1,93760), (93856,93880,1,93856), (119808,119833,1,119808),
    (119860,119885,1,119860), (119912,119937,1,119912), (119964,119966,2,119964), (119967,119973,3,119967),
    (119974,119977,3,119974), (119978,119980,1,119978), (119982,119989,1,119982), (120016,120041,1,120016),
    (120068,120069,1,120068), (120071,120074,1,120071), (120077,120084,1,120077), (120086,120092,1,120086),
    (120120,120121,1,120120), (120123,120126,1,120123), (120128,120132,1,120128), (120134,120134,1,120134),
    (120138,120144,1,120138), (120172,120197,1,120172), (120224,120249,1,120224), (120276,120301,1,120276),
    (120328,120353,1,120328), (120380,120405,1,120380), (120432,120457,1,120432), (120488,120512,1,120488),
    (120546,120570,1,120546), (120604,120628,1,120604), (120662,120686,1,120662), (120720,120744,1,120720),
    (120778,120778,1,120778), (125184,125217,1,125184), (127280,127305,1,127280), (127312,127337,1,127312),
    (127344,127369,1,127344)]

private def noteCaseMap : Array CaseRun :=
  #[(170,170,1,170), (181,181,1,924), (186,186,1,186), (223,223,1,1114112),
    (224,246,1,192), (248,254,1,216), (255,255,1,376), (257,303,2,256),
    (305,305,1,73), (307,311,2,306), (312,312,1,312), (314,328,2,313),
    (329,329,1,1114113), (331,375,2,330), (378,382,2,377), (383,383,1,83),
    (384,384,1,579), (387,389,2,386), (392,392,1,391), (396,396,1,395),
    (397,397,1,397), (402,402,1,401), (405,405,1,502), (409,409,1,408),
    (410,410,1,573), (411,411,1,42972), (414,414,1,544), (417,421,2,416),
    (424,424,1,423), (426,427,1,426), (429,432,3,428), (436,438,2,435),
    (441,441,1,440), (442,442,1,442), (445,445,1,444), (446,446,1,446),
    (447,447,1,503), (453,453,1,2228676), (454,454,1,452), (456,456,1,2228679),
    (457,457,1,455), (459,459,1,2228682), (460,460,1,458), (462,476,2,461),
    (477,477,1,398), (479,495,2,478), (496,496,1,1114114), (498,498,1,2228721),
    (499,499,1,497), (501,501,1,500), (505,543,2,504), (545,545,1,545),
    (547,563,2,546), (564,569,1,564), (572,572,1,571), (575,576,1,11390),
    (578,578,1,577), (583,591,2,582), (592,592,1,11375), (593,593,1,11373),
    (594,594,1,11376), (595,595,1,385), (596,596,1,390), (597,597,1,597),
    (598,599,1,393), (600,600,1,600), (601,601,1,399), (602,602,1,602),
    (603,603,1,400), (604,604,1,42923), (605,607,1,605), (608,608,1,403),
    (609,609,1,42924), (610,610,1,610), (611,611,1,404), (612,612,1,42955),
    (613,613,1,42893), (614,614,1,42922), (615,615,1,615), (616,616,1,407),
    (617,617,1,406), (618,618,1,42926), (619,619,1,11362), (620,620,1,42925),
    (621,622,1,621), (623,623,1,412), (624,624,1,624), (625,625,1,11374),
    (626,626,1,413), (627,628,1,627), (629,629,1,415), (630,636,1,630),
    (637,637,1,11364), (638,639,1,638), (640,640,1,422), (641,641,1,641),
    (642,642,1,42949), (643,643,1,425), (644,646,1,644), (647,647,1,42929),
    (648,648,1,430), (649,649,1,580), (650,651,1,433), (652,652,1,581),
    (653,657,1,653), (658,658,1,439), (659,662,3,659), (663,668,1,663),
    (669,669,1,42930), (670,670,1,42928), (671,696,1,671), (704,705,1,704),
    (736,740,1,736), (837,837,1,921), (881,883,2,880), (887,887,1,886),
    (890,890,1,890), (891,893,1,1021), (912,912,1,1114115), (940,940,1,902),
    (941,943,1,904), (944,944,1,1114116), (945,961,1,913), (962,962,1,931),
    (963,971,1,931), (972,972,1,908), (973,974,1,910), (976,976,1,914),
    (977,977,1,920), (981,981,1,934), (982,982,1,928), (983,983,1,975),
    (985,1007,2,984), (1008,1008,1,922), (1009,1009,1,929), (1010,1010,1,1017),
    (1011,1011,1,895), (1013,1013,1,917), (1016,1019,3,1015), (1020,1020,1,1020),
    (1072,1103,1,1040), (1104,1119,1,1024), (1121,1153,2,1120), (1163,1215,2,1162),
    (1218,1230,2,1217), (1231,1231,1,1216), (1233,1327,2,1232), (1376,1376,1,1376),
    (1377,1414,1,1329), (1415,1415,1,1114117), (1416,1416,1,1416), (4304,4346,1,7312),
    (4348,4348,1,4348), (4349,4351,1,7357), (5112,5117,1,5104), (7296,7296,1,1042),
    (7297,7297,1,1044), (7298,7298,1,1054), (7299,7300,1,1057), (7301,7301,1,1058),
    (7302,7302,1,1066), (7303,7303,1,1122), (7304,7304,1,42570), (7306,7306,1,7305),
    (7424,7544,1,7424), (7545,7545,1,42877), (7546,7548,1,7546), (7549,7549,1,11363),
    (7550,7565,1,7550), (7566,7566,1,42950), (7567,7615,1,7567), (7681,7829,2,7680),
    (7830,7834,1,1114118), (7835,7835,1,7776), (7836,7837,1,7836), (7839,7839,1,7839),
    (7841,7935,2,7840), (7936,7943,1,7944), (7952,7957,1,7960), (7968,7975,1,7976),
    (7984,7991,1,7992), (8000,8005,1,8008), (8016,8016,1,1114123), (8017,8017,1,8025),
    (8018,8018,1,1114124), (8019,8019,1,8027), (8020,8020,1,1114125), (8021,8021,1,8029),
    (8022,8022,1,1114126), (8023,8023,1,8031), (8032,8039,1,8040), (8048,8049,1,8122),
    (8050,8053,1,8136), (8054,8055,1,8154), (8056,8057,1,8184), (8058,8059,1,8170),
    (8060,8061,1,8186), (8064,8071,1,1114127), (8072,8079,1,3342359), (8080,8087,1,1114143),
    (8088,8095,1,3342375), (8096,8103,1,1114159), (8104,8111,1,3342391), (8112,8113,1,8120),
    (8114,8116,1,1114175), (8118,8119,1,1114178), (8124,8124,1,3342404), (8126,8126,1,921),
    (8130,8132,1,1114181), (8134,8135,1,1114184), (8140,8140,1,3342410), (8144,8145,1,8152),
    (8146,8147,1,1114187), (8150,8151,1,1114189), (8160,8161,1,8168), (8162,8164,1,1114191),
    (8165,8165,1,8172), (8166,8167,1,1114194), (8178,8180,1,1114196), (8182,8183,1,1114199),
    (8188,8188,1,3342425), (8305,8305,1,8305), (8319,8319,1,8319), (8336,8348,1,8336),
    (8458,8458,1,8458), (8462,8463,1,8462), (8467,8467,1,8467), (8495,8495,1,8495),
    (8500,8500,1,8500), (8505,8508,3,8505), (8509,8509,1,8509), (8518,8521,1,8518),
    (8526,8526,1,8498), (8560,8575,1,8544), (8580,8580,1,8579), (9424,9449,1,9398),
    (11312,11359,1,11264), (11361,11361,1,11360), (11365,11365,1,570), (11366,11366,1,574),
    (11368,11372,2,11367), (11377,11377,1,11377), (11379,11379,1,11378), (11380,11380,1,11380),
    (11382,11382,1,11381), (11383,11389,1,11383), (11393,11491,2,11392), (11492,11492,1,11492),
    (11500,11502,2,11499), (11507,11507,1,11506), (11520,11557,1,4256), (11559,11559,1,4295),
    (11565,11565,1,4301), (42561,42605,2,42560), (42625,42651,2,42624), (42652,42653,1,42652),
    (42787,42799,2,42786), (42800,42801,1,42800), (42803,42863,2,42802), (42864,42872,1,42864),
    (42874,42876,2,42873), (42879,42887,2,42878), (42892,42892,1,42891), (42894,42894,1,42894),
    (42897,42899,2,42896), (42900,42900,1,42948), (42901,42901,1,42901), (42903,42921,2,42902),
    (42927,42927,1,42927), (42933,42947,2,42932), (42952,42954,2,42951), (42957,42971,2,42956),
    (42993,42996,1,42993), (42998,42998,1,42997), (43000,43002,1,43000), (43824,43858,1,43824),
    (43859,43859,1,42931), (43860,43866,1,43860), (43868,43881,1,43868), (43888,43967,1,5024),
    (64256,64262,1,1114202), (64275,64279,1,1114209), (65345,65370,1,65313), (66600,66639,1,66560),
    (66776,66811,1,66736), (66967,66977,1,66928), (66979,66993,1,66940), (66995,67001,1,66956),
    (67003,67004,1,66964), (67456,67459,3,67456), (67460,67461,1,67460), (67463,67504,1,67463),
    (67506,67514,1,67506), (68800,68850,1,68736), (68976,68997,1,68944), (71872,71903,1,71840),
    (93792,93823,1,93760), (93883,93907,1,93856), (119834,119859,1,119834), (119886,119892,1,119886),
    (119894,119911,1,119894), (119938,119963,1,119938), (119990,119993,1,119990), (119995,119997,2,119995),
    (119998,120003,1,119998), (120005,120015,1,120005), (120042,120067,1,120042), (120094,120119,1,120094),
    (120146,120171,1,120146), (120198,120223,1,120198), (120250,120275,1,120250), (120302,120327,1,120302),
    (120354,120379,1,120354), (120406,120431,1,120406), (120458,120485,1,120458), (120514,120538,1,120514),
    (120540,120545,1,120540), (120572,120596,1,120572), (120598,120603,1,120598), (120630,120654,1,120630),
    (120656,120661,1,120656), (120688,120712,1,120688), (120714,120719,1,120714), (120746,120770,1,120746),
    (120772,120777,1,120772), (120779,120779,1,120779), (122624,122633,1,122624), (122635,122654,1,122635),
    (122661,122666,1,122661), (122928,122989,1,122928), (125218,125251,1,125184)]

private def upperParts : Array String :=
  #["SS", "ʼN", "J̌", "Ϊ́", "Ϋ́", "ԵՒ", "H̱", "T̈", "W̊", "Y̊", "Aʾ", "Υ̓",
    "Υ̓̀", "Υ̓́", "Υ̓͂", "ἈΙ", "ἉΙ", "ἊΙ", "ἋΙ", "ἌΙ", "ἍΙ", "ἎΙ", "ἏΙ", "ἈΙ",
    "ἉΙ", "ἊΙ", "ἋΙ", "ἌΙ", "ἍΙ", "ἎΙ", "ἏΙ", "ἨΙ", "ἩΙ", "ἪΙ", "ἫΙ", "ἬΙ",
    "ἭΙ", "ἮΙ", "ἯΙ", "ἨΙ", "ἩΙ", "ἪΙ", "ἫΙ", "ἬΙ", "ἭΙ", "ἮΙ", "ἯΙ", "ὨΙ",
    "ὩΙ", "ὪΙ", "ὫΙ", "ὬΙ", "ὭΙ", "ὮΙ", "ὯΙ", "ὨΙ", "ὩΙ", "ὪΙ", "ὫΙ", "ὬΙ",
    "ὭΙ", "ὮΙ", "ὯΙ", "ᾺΙ", "ΑΙ", "ΆΙ", "Α͂", "Α͂Ι", "ΑΙ", "ῊΙ", "ΗΙ", "ΉΙ",
    "Η͂", "Η͂Ι", "ΗΙ", "Ϊ̀", "Ϊ́", "Ι͂", "Ϊ͂", "Ϋ̀", "Ϋ́", "Ρ̓", "Υ͂", "Ϋ͂",
    "ῺΙ", "ΩΙ", "ΏΙ", "Ω͂", "Ω͂Ι", "ΩΙ", "FF", "FI", "FL", "FFI", "FFL", "ST",
    "ST", "ՄՆ", "ՄԵ", "ՄԻ", "ՎՆ", "ՄԽ"]

private def caseLookup (rs : Array CaseRun) (c : Nat) : Option Nat :=
  go (rs.size.log2+1) 0 rs.size
where
  go : Nat → Nat → Nat → Option Nat
    | 0, _, _ => none
    | fuel+1, lo, hi => do
      let mid := (lo + hi) / 2
      let (a,b,stride,out) ← rs[mid]?
      if c < a then go fuel lo mid
      else if c > b then go fuel (mid+1) hi
      else if (c-a) % stride == 0 then some (out+c-a) else none

-- Casing result space: scalar, or 0x110000 + multi-scalar entry. Adding
-- 0x220000 marks a mapping of a character without the Lowercase property.
private def nonAsciiCase (c : Char) : Bool × List Char := Id.run do
  let some tag := caseLookup noteCaseMap c.toNat | return (false,[c])
  let low := tag < 0x220000
  let n := if low then tag else tag - 0x220000
  let chars := if n < 0x110000 then [Char.ofNat n] else (upperParts[n-0x110000]?.getD "").toList
  return (low,chars)

-- Notations use shouting kebab case. An acronym is not split into its letters.
private def noteChars (prevLower : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if c.toNat < 128 then
      let out := if c == '_' then '-' else c.toUpper
      let rest := noteChars c.isLower cs
      if prevLower && c.isUpper then '-' :: out :: rest else out :: rest
    else
      let (low, out) := nonAsciiCase c
      let rest := out ++ noteChars low cs
      if prevLower && (caseLookup noteCaps c.toNat).isSome then '-' :: rest else rest

private def normNotation (s : String) := String.ofList (noteChars false s.toList)

private def tick? : List Char → Option (String × List Char)
  | '`' :: cs => do
    let name := cs.takeWhile fnChar
    guard (!name.isEmpty)
    let '`' :: rest := cs.dropWhile fnChar | none
    return (String.ofList name, rest)
  | _ => none

def backtickFn? (s : String) : Option String := do
  let (name, []) ← tick? s.toList | none
  return name

-- Quotation is recognized at the start of a literal, not midway through it.
-- Escaped quotation marks and other backslashes remain in the literal.
private def quotedAux (q : Char) (esc : Bool) (rev : List Char) :
    List Char → Option (String × List Char)
  | [] => none
  | c :: cs => if c == q && !esc then some (String.ofList rev.reverse, cs)
    else quotedAux q (c == '\\' && !esc) (c :: rev) cs

private def quoted? : List Char → Option (String × List Char)
  | q :: cs => if q == '"' || q == '\'' then quotedAux q false [] cs else none
  | [] => none

private def span (f : Char → Bool) (cs : List Char) : String × List Char :=
  (String.ofList (cs.takeWhile f), cs.dropWhile f)

private def readLiteral (f : Char → Bool) (cs : List Char) :=
  (quoted? cs).getD (span f cs)

-- A choice list consumes at least one pipe per recursive item. Bounding the
-- number of items by the input length leaves no user-visible recursion limit.
private def choiceList (fuel : Nat) (rev : List String) (cs : List Char) :
    Option (List String × List Char) := do
  match fuel with
  | 0 => none
  | fuel+1 =>
    guard (!(cs.head? == some '=' || cs.head? == some '`'))
    let (v, tail) := readLiteral (fun c => c != ']' && c != '|') cs
    match tail with
    | ']' :: rest => return ((v :: rev).reverse, rest)
    | '|' :: rest => choiceList fuel (v :: rev) rest
    | _ => none

private def choices (p : Param) (cs : List Char) : Option (Param × List Char) := do
  let skip := cs.head? == some '?'
  if let some (name, ']' :: rest) := tick? (if skip then cs.drop 1 else cs) then
    return ({ p with choiceFn := name, validateFn := !skip }, rest)
  let useDefault := cs.head? == some '='
  let (ws, rest) ← choiceList (cs.length+1) [] (if useDefault then cs.drop 1 else cs)
  guard (!useDefault || ws.length ≥ 2)
  return ({ p with choices := ws, required := p.required && !useDefault, defaultVal := if useDefault then ws.head? else none }, rest)

private def modifier (p : Param) : List Char → Option (Param × List Char)
  | '!' :: rest => if p.kind == .flag then none else some ({ p with required := true }, rest)
  | '~' :: rest => if p.kind == .flag then none else
      some ({ p with terminated := true, multi := p.kind == .arg }, rest)
  | c :: rest => if c == '+' || c == '*' then do
      guard (p.kind != .flag || c == '*')
      let p := { p with multi := true, required := c == '+' }
      if let d :: ds := rest then
        if p.kind != .flag && ",;:@|/".toList.contains d then
          return ({ p with delim := String.singleton d }, ds)
      return (p,rest)
    else some (p,c :: rest)
  | [] => some (p,[])

private def values (p : Param) : List Char → Option (Param × List Char × Option String)
  | '[' :: cs => do
    guard (p.kind != .flag)
    let (p, rest) ← choices p cs
    return (p, rest, none)
  | '=' :: cs => do
    guard (p.kind != .flag && !p.required && !p.multi && !p.terminated)
    if let some (f, rest) := tick? cs then
      return ({ p with defaultVal := some ("`" ++ f ++ "`") }, rest, some f)
    let (v, rest) := readLiteral (fun c => !textSpace c) cs
    return ({ p with defaultVal := some v }, rest, none)
  | cs => some (p, cs, none)

private def bindEnv (p : Param) (cs : List Char) : Param × List Char :=
  match p.kind, cs with
  | .env, _ => (p, cs)
  | _, ' ' :: '$' :: '$' :: rest => ({ p with bindEnv := (sanitize p.id).toUpper }, rest)
  | _, ' ' :: '$' :: rest =>
    let (key, tail) := span (fun c => c.isUpper || c == '_') rest
    if key.isEmpty then (p,cs) else ({ p with bindEnv := key }, tail)
  | _, _ => (p,cs)

private def angle (depth : Nat) (rev : List Char) : List Char → Option (String × List Char)
  | [] => none
  | '>' :: cs => match depth with
    | 0 => some (normNotation (String.ofList rev.reverse), cs)
    | n+1 => angle n ('>' :: rev) cs
  | '<' :: cs => angle (depth+1) ('<' :: rev) cs
  | c :: cs => angle depth (c :: rev) cs

private def endDesc (cs : List Char) : Option String := do
  guard (cs.isEmpty || cs.head?.any hspace)
  return trimText (String.ofList cs)

-- A notation or environment binding needs *one space* before it. With more
-- whitespace the same token is prose. Positionals have at most one notation.
private def notes (k : Kind) (fuel : Nat) (rev : List String) (cs : List Char) :
    Option (List String × String) := do
  if let n+1 := fuel then
    if let ' ' :: '<' :: rest := cs then
      if (k == .option || (k == .arg && rev.isEmpty)) then
        if let some (v, tail) := angle 0 [] rest then
          return ← notes k n (v :: rev) tail
  return (rev.reverse, ← endDesc cs)

private def suffixes (raw : String) : String × Bool × Bool :=
  let colon := raw.endsWith ":"
  let s := if colon then (raw.dropEnd 1).toString else raw
  let dash := s.endsWith "-"
  (if dash then (s.dropEnd 1).toString else s,
   dash && !s.endsWith "--", colon && !raw.endsWith "::")

private def paramBody (k : Kind) (lineNo : Nat) (shortName sigil raw : String)
    (tail : List Char) : Option (Param × Option String) := do
  guard (!raw.isEmpty)
  let (name, prefixed, assigned) := if signed k then suffixes raw else (raw, false, false)
  let id := if sigil == "+" then "plus_" ++ name else name
  let longName := if signed k then sigil ++ name else ""
  let p : Param := { kind := k, id, longName, shortName, prefixed, assigned, lineNo }
  let (p, tail) ← modifier p tail
  let (p, tail, ref) ← values p tail
  let (p, tail) := bindEnv p tail
  let (ns, desc) ← notes k (tail.length+1) [] tail
  let ns := if ns.isEmpty && (k == .option || k == .arg) then [normNotation name] else ns
  return ({ p with notations := ns, desc }, ref)

private def longForm (k : Kind) (lineNo : Nat) (shortName : String) (cs : List Char) :
    Option (Param × Option String) := do
  let (sigil, cs) ← match cs with
    | '-' :: '-' :: cs =>
      if cs.head? == some '-' then none else some ("--", cs)
    | '-' :: cs => some ("-", cs)
    | '+' :: cs => some ("+", cs)
    | _ => none
  let (name,tail) := span nameChar cs
  paramBody k lineNo shortName sigil name tail

/-- Also retain the reference of a function default, distinguishing a literal
    whose quoted contents happen to be backticks. -/
def readParam? (k : Kind) (s : String) (lineNo : Nat) : Option (Param × Option String) := do
  let cs := unspace s.toList
  if !signed k then
    let (name, tail) := span nameChar cs
    return ← paramBody k lineNo "" "" name tail
  let sg :: rest := cs | none
  guard (sg == '-' || sg == '+')
  if let c :: sep :: other := rest then
    if isShort c && hspace sep then
      if let some p := longForm k lineNo (String.ofList [sg,c]) (unspace other) then return p
  if let some p := longForm k lineNo "" cs then return p
  if k == .option then
    let (name, tail) := span nameChar rest
    return ← paramBody k lineNo "" (String.singleton sg) name tail
  let c :: tail := rest | none
  guard (isShort c)
  paramBody k lineNo "" (String.singleton sg) (String.singleton c) tail

def parse? (k : Kind) (s : String) (lineNo : Nat) : Option Param :=
  (readParam? k s lineNo).map Prod.fst

end Argc.ParserParam
