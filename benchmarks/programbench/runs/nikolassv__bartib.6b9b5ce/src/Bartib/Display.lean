import Bartib.Types
namespace Bartib.Display
open Bartib.Types

-- Search a table ordered by `key`. Returns 0 below the first key.
private def floorIndex {α : Type} [Inhabited α] (a : Array α) (key : α → Nat) (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | fuel+1, lo, hi =>
      if hi ≤ lo + 1 then lo else
        let m := (lo + hi) / 2
        if key (a.getD m default) ≤ n then go fuel m hi else go fuel lo m
  go a.size 0 a.size

private structure Shift where
  first : Nat
  last : Nat
  stride : Nat
  dst : Nat
  deriving Inhabited

-- Coalesced from scalar-wise JS toLowerCase: first through last, every stride,
-- maps by translation taking first to dst. U+0130 expands and is handled below.
private def shifts : Array Shift := #[
  ⟨65,90,1,97⟩, ⟨192,214,1,224⟩, ⟨216,222,1,248⟩, ⟨256,302,2,257⟩, ⟨306,310,2,307⟩,
  ⟨313,327,2,314⟩, ⟨330,374,2,331⟩, ⟨376,376,1,255⟩, ⟨377,381,2,378⟩, ⟨385,385,1,595⟩,
  ⟨386,388,2,387⟩, ⟨390,390,1,596⟩, ⟨391,391,1,392⟩, ⟨393,394,1,598⟩, ⟨395,395,1,396⟩,
  ⟨398,398,1,477⟩, ⟨399,399,1,601⟩, ⟨400,400,1,603⟩, ⟨401,401,1,402⟩, ⟨403,403,1,608⟩,
  ⟨404,404,1,611⟩, ⟨406,406,1,617⟩, ⟨407,407,1,616⟩, ⟨408,408,1,409⟩, ⟨412,412,1,623⟩,
  ⟨413,413,1,626⟩, ⟨415,415,1,629⟩, ⟨416,420,2,417⟩, ⟨422,422,1,640⟩, ⟨423,423,1,424⟩,
  ⟨425,425,1,643⟩, ⟨428,428,1,429⟩, ⟨430,430,1,648⟩, ⟨431,431,1,432⟩, ⟨433,434,1,650⟩,
  ⟨435,437,2,436⟩, ⟨439,439,1,658⟩, ⟨440,440,1,441⟩, ⟨444,444,1,445⟩, ⟨452,452,1,454⟩,
  ⟨453,453,1,454⟩, ⟨455,455,1,457⟩, ⟨456,456,1,457⟩, ⟨458,458,1,460⟩, ⟨459,475,2,460⟩,
  ⟨478,494,2,479⟩, ⟨497,497,1,499⟩, ⟨498,500,2,499⟩, ⟨502,502,1,405⟩, ⟨503,503,1,447⟩,
  ⟨504,542,2,505⟩, ⟨544,544,1,414⟩, ⟨546,562,2,547⟩, ⟨570,570,1,11365⟩, ⟨571,571,1,572⟩,
  ⟨573,573,1,410⟩, ⟨574,574,1,11366⟩, ⟨577,577,1,578⟩, ⟨579,579,1,384⟩, ⟨580,580,1,649⟩,
  ⟨581,581,1,652⟩, ⟨582,590,2,583⟩, ⟨880,882,2,881⟩, ⟨886,886,1,887⟩, ⟨895,895,1,1011⟩,
  ⟨902,902,1,940⟩, ⟨904,906,1,941⟩, ⟨908,908,1,972⟩, ⟨910,911,1,973⟩, ⟨913,929,1,945⟩,
  ⟨931,939,1,963⟩, ⟨975,975,1,983⟩, ⟨984,1006,2,985⟩, ⟨1012,1012,1,952⟩, ⟨1015,1015,1,1016⟩,
  ⟨1017,1017,1,1010⟩, ⟨1018,1018,1,1019⟩, ⟨1021,1023,1,891⟩, ⟨1024,1039,1,1104⟩, ⟨1040,1071,1,1072⟩,
  ⟨1120,1152,2,1121⟩, ⟨1162,1214,2,1163⟩, ⟨1216,1216,1,1231⟩, ⟨1217,1229,2,1218⟩, ⟨1232,1326,2,1233⟩,
  ⟨1329,1366,1,1377⟩, ⟨4256,4293,1,11520⟩, ⟨4295,4295,1,11559⟩, ⟨4301,4301,1,11565⟩, ⟨5024,5103,1,43888⟩,
  ⟨5104,5109,1,5112⟩, ⟨7305,7305,1,7306⟩, ⟨7312,7354,1,4304⟩, ⟨7357,7359,1,4349⟩, ⟨7680,7828,2,7681⟩,
  ⟨7838,7838,1,223⟩, ⟨7840,7934,2,7841⟩, ⟨7944,7951,1,7936⟩, ⟨7960,7965,1,7952⟩, ⟨7976,7983,1,7968⟩,
  ⟨7992,7999,1,7984⟩, ⟨8008,8013,1,8000⟩, ⟨8025,8031,2,8017⟩, ⟨8040,8047,1,8032⟩, ⟨8072,8079,1,8064⟩,
  ⟨8088,8095,1,8080⟩, ⟨8104,8111,1,8096⟩, ⟨8120,8121,1,8112⟩, ⟨8122,8123,1,8048⟩, ⟨8124,8124,1,8115⟩,
  ⟨8136,8139,1,8050⟩, ⟨8140,8140,1,8131⟩, ⟨8152,8153,1,8144⟩, ⟨8154,8155,1,8054⟩, ⟨8168,8169,1,8160⟩,
  ⟨8170,8171,1,8058⟩, ⟨8172,8172,1,8165⟩, ⟨8184,8185,1,8056⟩, ⟨8186,8187,1,8060⟩, ⟨8188,8188,1,8179⟩,
  ⟨8486,8486,1,969⟩, ⟨8490,8490,1,107⟩, ⟨8491,8491,1,229⟩, ⟨8498,8498,1,8526⟩, ⟨8544,8559,1,8560⟩,
  ⟨8579,8579,1,8580⟩, ⟨9398,9423,1,9424⟩, ⟨11264,11311,1,11312⟩, ⟨11360,11360,1,11361⟩, ⟨11362,11362,1,619⟩,
  ⟨11363,11363,1,7549⟩, ⟨11364,11364,1,637⟩, ⟨11367,11371,2,11368⟩, ⟨11373,11373,1,593⟩, ⟨11374,11374,1,625⟩,
  ⟨11375,11375,1,592⟩, ⟨11376,11376,1,594⟩, ⟨11378,11378,1,11379⟩, ⟨11381,11381,1,11382⟩, ⟨11390,11391,1,575⟩,
  ⟨11392,11490,2,11393⟩, ⟨11499,11501,2,11500⟩, ⟨11506,11506,1,11507⟩, ⟨42560,42604,2,42561⟩, ⟨42624,42650,2,42625⟩,
  ⟨42786,42798,2,42787⟩, ⟨42802,42862,2,42803⟩, ⟨42873,42875,2,42874⟩, ⟨42877,42877,1,7545⟩, ⟨42878,42886,2,42879⟩,
  ⟨42891,42891,1,42892⟩, ⟨42893,42893,1,613⟩, ⟨42896,42898,2,42897⟩, ⟨42902,42920,2,42903⟩, ⟨42922,42922,1,614⟩,
  ⟨42923,42923,1,604⟩, ⟨42924,42924,1,609⟩, ⟨42925,42925,1,620⟩, ⟨42926,42926,1,618⟩, ⟨42928,42928,1,670⟩,
  ⟨42929,42929,1,647⟩, ⟨42930,42930,1,669⟩, ⟨42931,42931,1,43859⟩, ⟨42932,42946,2,42933⟩, ⟨42948,42948,1,42900⟩,
  ⟨42949,42949,1,642⟩, ⟨42950,42950,1,7566⟩, ⟨42951,42953,2,42952⟩, ⟨42955,42955,1,612⟩, ⟨42956,42970,2,42957⟩,
  ⟨42972,42972,1,411⟩, ⟨42997,42997,1,42998⟩, ⟨65313,65338,1,65345⟩, ⟨66560,66599,1,66600⟩, ⟨66736,66771,1,66776⟩,
  ⟨66928,66938,1,66967⟩, ⟨66940,66954,1,66979⟩, ⟨66956,66962,1,66995⟩, ⟨66964,66965,1,67003⟩, ⟨68736,68786,1,68800⟩,
  ⟨68944,68965,1,68976⟩, ⟨71840,71871,1,71872⟩, ⟨93760,93791,1,93792⟩, ⟨93856,93880,1,93883⟩, ⟨125184,125217,1,125218⟩]

-- Unicode property runs, from standard JS Unicode properties. Each decimal
-- entry is 64 * run length + flags, covering consecutive scalars from U+0000.
-- Low two bits: 1 Cased, 2 Case_Ignorable (takes precedence). Remaining
-- flags: 4 Mn/Me/Cf/Cc, 8 Emoji_Presentation, 16 Ps/Pi, 32 Pe/Pf.
private def makePropTable (blocks : List String) : Array (Nat × Nat) := Id.run do
  let mut pos := 0
  let mut table := #[]
  for block in blocks do
    for field in block.splitOn " " do
      let v := field.toNat?.getD 0
      table := table.push (pos, v % 64)
      pos := pos + v / 64
  return table

private def propTable : Array (Nat × Nat) := makePropTable [
  "2052 448 66 80 96 256 66 704 66 384 1665 80 64 96 66 64 66 1665 80 64 96 64 2116 512 66 64 65 80 64 70 64 66",
  "256 66 65 64 130 64 65 96 256 1473 64 1985 64 12481 64 257 256 13313 128 1665 5122 7174 257 130 129 128 66 193 64 65 256 130",
  "65 66 193 64 65 64 1281 64 5313 64 8897 64 454 10625 64 2433 128 66 320 66 2625 512 2886 64 70 64 134 64 134 64 70 2816",
  "66 704 390 640 710 64 70 2240 66 640 1350 1024 70 6464 518 64 390 130 134 64 262 2112 70 64 70 1920 1734 5824 710 3712 582 130",
  "256 66 128 70 1536 262 66 582 66 198 66 326 2752 198 2816 66 448 134 320 582 2624 66 3654 3520 70 64 70 256 518 256 70 192",
  "454 640 134 832 66 960 70 3712 70 256 262 512 70 1280 134 1664 70 128 134 3648 70 256 134 256 134 128 198 192 70 1920 134 192",
  "70 704 134 3648 70 256 326 64 134 256 70 1280 134 1408 390 64 70 3712 70 128 70 64 262 512 70 448 134 704 134 1920 70 3904",
  "70 768 70 3200 70 192 70 3520 70 64 198 320 198 64 262 448 134 704 134 1856 70 3712 70 128 70 384 70 320 134 1280 134 1792",
  "134 3648 134 256 262 512 70 1280 134 1856 70 4608 70 448 198 64 70 5760 70 128 454 704 66 518 6272 70 128 582 576 66 64 454",
  "4672 134 1728 70 64 70 64 70 80 96 80 96 3264 902 64 326 64 134 320 710 64 2310 576 70 6528 262 64 390 64 134 128 134",
  "1600 134 256 198 1024 262 832 70 128 134 384 70 960 70 128 2433 64 65 320 65 128 2753 64 66 193 38720 198 4096 5505 128 385 42816",
  "80 96 7488 198 1856 134 1920 134 1920 134 4096 134 64 454 512 70 128 710 192 66 320 70 2880 326 3264 66 4160 134 2176 70 7552 198",
  "256 134 576 70 384 198 14016 134 128 70 3712 70 64 454 64 70 64 70 128 518 384 646 128 70 2496 66 512 2950 128 774 1280 262",
  "3072 70 64 326 64 70 320 70 2560 582 768 134 2048 262 128 134 64 198 3584 70 64 134 192 70 64 198 3712 518 128 134 4096 386",
  "128 705 320 2753 128 193 1024 198 64 838 64 454 256 70 384 70 192 134 384 2817 4034 833 66 2177 2370 4102 17793 128 385 128 2433 128",
  "385 128 513 64 65 64 65 64 65 64 1985 128 3393 64 449 66 65 194 193 64 449 194 257 128 385 64 194 833 194 128 193 64",
  "449 130 768 326 512 82 98 208 96 144 256 66 128 66 128 326 640 80 96 640 80 96 1600 326 64 646 64 66 704 80 96 66",
  "832 80 96 64 834 3264 2118 1088 65 256 65 128 641 64 65 192 321 384 65 64 65 64 65 64 257 64 385 256 65 128 257 320",
  "321 256 65 1088 2049 192 129 24768 80 96 80 96 896 136 832 80 96 12160 264 192 72 128 72 12416 3329 17600 136 1344 136 3200 776 2752",
  "72 1216 72 832 72 512 136 1088 136 320 136 512 72 320 72 1344 72 448 136 64 72 256 72 128 72 448 72 256 136 1792 72 2240",
  "72 64 72 256 200 64 72 1024 80 96 80 96 80 96 80 96 80 96 80 96 80 96 1984 200 1536 72 896 72 320 80 96 1984",
  "80 96 80 96 80 96 80 96 80 96 25792 80 96 80 96 80 96 80 96 80 96 80 96 80 96 80 96 80 96 80 96 80",
  "96 4032 80 96 80 96 2048 80 96 18240 136 3264 72 256 72 10880 7937 130 6593 384 257 198 129 768 2433 64 65 320 65 4160 66 960",
  "70 6144 2054 128 80 96 80 96 192 80 96 64 80 96 896 80 96 128 80 96 80 96 80 96 80 96 80 96 320 66 1152 80",
  "1152 80 96 80 96 80 96 80 96 27136 66 128 80 96 80 96 80 96 80 96 80 96 128 80 96 80 96 80 96 80 96 64",
  "80 160 640 262 192 322 320 66 5952 134 258 5952 194 1820032 66 80000 386 17280 66 3264 2945 64 262 64 646 64 66 1793 130 134 5120 134",
  "896 2178 4993 66 1473 194 257 64 4929 1280 258 129 64 130 65 448 70 192 70 256 70 1600 134 320 70 9664 134 1664 1158 832 70 2432",
  "518 1600 710 2944 198 3072 70 128 262 128 134 1088 66 1344 70 66 4224 390 128 134 128 134 768 70 512 70 2240 66 704 70 3264 70",
  "64 198 128 134 320 134 64 70 1728 66 896 134 320 130 64 70 3648 2753 322 577 194 256 5121 2368 70 128 70 256 70 1295488 449 768",
  "321 384 70 9408 1090 24256 96 80 12288 1030 192 66 192 80 96 448 1030 320 80 96 80 96 80 96 80 96 80 96 80 96 80 96",
  "80 96 128 80 96 576 66 128 66 192 80 96 80 96 80 96 10240 70 448 66 80 96 256 66 704 66 384 1665 80 64 96 66",
  "64 66 1665 80 64 96 64 80 96 64 80 96 768 66 2880 130 4288 66 1344 198 32832 70 14464 70 9536 326 8512 5121 6144 2305 256 2305",
  "7424 705 64 961 64 449 64 129 64 705 64 961 64 449 64 129 28864 386 64 2690 64 578 37248 198 64 134 320 262 2560 198 256 70",
  "10560 134 26176 3265 832 3265 3136 262 2432 66 64 1409 192 326 64 66 1409 18752 134 1536 66 3328 390 4480 710 3136 262 7872 70 3456 966 2624",
  "70 128 134 640 198 3136 262 128 134 128 70 256 70 640 70 3200 198 2304 326 64 518 3968 70 768 134 3328 582 640 262 128 70 6080",
  "198 128 70 64 134 384 70 128 70 10048 70 192 518 1344 134 3648 134 192 70 2368 454 192 326 4480 390 832 70 64 70 64 70 896",
  "134 5440 518 128 198 64 70 1472 70 5376 390 64 70 256 134 64 134 15232 262 384 134 64 134 1728 134 5440 518 128 70 64 134 6784",
  "70 64 70 128 390 64 70 6464 70 64 70 128 262 64 326 16576 582 64 134 6464 4097 5824 134 64 70 256 70 9216 262 128 134 256",
  "70 2048 646 2560 390 128 262 512 70 576 390 128 198 2944 838 64 134 12672 70 64 198 64 70 12864 454 64 390 64 70 5248 1414 128",
  "454 64 134 64 134 7808 390 192 70 64 134 64 454 64 70 4608 134 192 70 64 70 4160 66 17984 134 704 134 3328 326 320 70 64",
  "70 1472 70 341312 1094 384 966 733696 774 192 198 159744 326 3776 454 576 258 32512 194 2560 130 13504 4097 2048 1601 128 1601 7872 70 4032 262 834",
  "4096 130 64 66 70 832 130 1048320 258 64 450 64 130 206720 134 64 262 300800 2950 128 1478 34816 198 576 1030 128 454 1920 262 9472 198 28352",
  "5441 64 4545 64 129 128 65 128 129 128 257 64 769 64 65 64 449 64 4161 64 257 128 513 64 449 64 1793 64 257 64 321 64",
  "65 192 449 64 21761 128 1601 64 1601 64 1985 64 1601 64 1985 64 1601 64 1985 64 1601 64 1985 64 1601 64 513 36096 3526 256 3206 512",
  "70 896 70 1408 326 64 966 70656 641 64 1281 384 385 13632 454 64 1094 128 454 64 134 64 326 320 3970 2112 70 10240 454 450 23552 70",
  "3904 262 32448 66 262 16256 134 15552 70 128 70 448 134 320 70 576 66 29696 454 2624 4353 454 66 110080 72 12928 72 6144 1665 384 1665 384",
  "1665 256 72 128 648 4800 1672 64 72 1536 72 1280 72 128 328 64 200 1344 136 11136 2120 768 584 64 4488 64 1416 768 2760 256 328 768",
  "1096 192 72 192 200 330 4040 64 72 64 11976 128 4040 832 264 64 1544 1152 72 1664 136 832 72 5504 5448 3072 4488 384 72 192 200 128",
  "264 192 264 704 136 448 584 14528 776 256 72 18112 3016 64 648 64 11848 7168 840 192 712 192 3656 64 72 256 1032 128 776 256 648 50414080",
  "70 1920 6150 8192 15366 12551168"]

private def props (c : Char) : Nat :=
  let n := c.toNat
  if n ≥ 128 then (propTable.getD (floorIndex propTable Prod.fst n) (0,0)).2
  else if c.isAlpha then 1
  else if n < 32 || n == 127 then 4
  else if n == 39 || n == 46 || n == 58 || n == 94 || n == 96 then 2
  else if c == '(' || c == '[' || c == '{' then 16
  else if c == ')' || c == ']' || c == '}' then 32
  else 0

private def pushLower (buf : String) (c : Char) : String :=
  let n := c.toNat
  if n < 128 then buf.push c.toLower
  else if n == 0x0130 then (buf.push 'i').push (Char.ofNat 0x0307)
  else
    let r := shifts.getD (floorIndex shifts Shift.first n) default
    if r.first ≤ n && n ≤ r.last && (n-r.first) % r.stride == 0 then
      buf.push (Char.ofNat (r.dst + (n-r.first)))
    else buf.push c

private def casedAhead : List Char → Bool
  | [] => false
  | c :: rest =>
    let k := props c % 4
    if k == 2 then casedAhead rest else k == 1

private def lowerWithSigma : List Char → Bool → String → String
  | [], _, buf => buf
  | c :: rest, wasCased, buf =>
    let k := props c % 4
    let nextBuf := if c == 'Σ' && wasCased && !casedAhead rest then buf.push 'ς' else pushLower buf c
    lowerWithSigma rest (if k == 2 then wasCased else k == 1) nextBuf

/-- Locale-independent Unicode lowercase, including expansion and final sigma. -/
def lower (s : String) : String :=
  if s.contains 'Σ' then lowerWithSigma s.toList false "" else s.foldl pushLower ""

private def between (n lo hi : Nat) : Bool := lo ≤ n && n ≤ hi

-- Broad full-width blocks (including supplementary ideographs and kana).
-- Ambiguous-width characters are kept narrow. No locale/terminal queries.
private def wideBlock (n : Nat) : Bool :=
  n ≥ 0x1100 && (
    n ≤ 0x115F || between n 0x2329 0x232A ||
    (between n 0x2E80 0xA4CF && n != 0x303F) || between n 0xA960 0xA97C ||
    between n 0xAC00 0xD7A3 || between n 0xF900 0xFAFF ||
    between n 0xFE10 0xFE19 || between n 0xFE30 0xFE6F ||
    between n 0xFF01 0xFF60 || between n 0xFFE0 0xFFE6 ||
    between n 0x16FE0 0x18DFF || between n 0x1AFF0 0x1B2FF ||
    between n 0x1F200 0x1F251 || between n 0x20000 0x2FFFD || between n 0x30000 0x3FFFD)

private def regional (n : Nat) : Bool := between n 0x1F1E6 0x1F1FF

private def cells (n flags : Nat) : Nat :=
  if flags / 4 % 2 == 1 || between n 0x1160 0x11FF || between n 0xD7B0 0xD7FF then 0
  else if !regional n && (flags / 8 % 2 == 1 || wideBlock n) then 2
  else 1

private inductive Cut where
  | word | ideo | openP | closeP | glue | breakAfter | extender | joiner | region
  deriving Inhabited, BEq

private def cutClass (c : Char) (n flags span : Nat) : Cut :=
  if n == 0x200D then .joiner
  else if n == 0xA0 || n == 0x2007 || n == 0x2011 || n == 0x202F || n == 0x2060 || n == 0xFEFF then .glue
  else if c == '-' || c == '/' || c == '\t' || n == 0x00AD || n == 0x2010 || n == 0x2013 ||
          n == 0x1680 || between n 0x2000 0x200B || n == 0x205F || n == 0x3000 then .breakAfter
  else if span == 0 || between n 0x1F3FB 0x1F3FF then .extender
  else if flags / 16 % 2 == 1 then .openP
  else if flags / 32 % 2 == 1 || "!?.,:;%".contains c ||
          (n ≥ 0x2000 && "！？、。，：；％・‥…ーぁぃぅぇぉっゃゅょゎゕゖァィゥェォッャュョヮヵヶ".contains c) then .closeP
  else if regional n then .region
  else if span == 2 || between n 0xFF66 0xFF9D || n == 0x2014 then .ideo
  else .word

private def attached (l r : Cut) : Bool :=
  l == .joiner || r == .joiner || r == .extender || (l == .region && r == .region)

private def canCut (l r : Cut) : Bool :=
  !(attached l r || l == .glue || r == .glue || l == .openP || r == .closeP || r == .breakAfter) &&
    (l == .ideo || r == .ideo || l == .region || r == .region || l == .breakAfter)

private structure Piece where
  body : String := ""
  cols : Nat := 0
  gap : Nat := 0
  deriving Inhabited

-- A gap is specifically a run of U+0020; it is omitted only at a line end.
-- Non-ASCII spaces stay in the text. Insert emergency cuts in overlong words,
-- but don't detach a combining mark or cut through a joined emoji / flag pair.
private def pieces (width : Nat) (s : String) : Array Piece := Id.run do
  let mut result := #[]
  let mut p : Piece := {}
  let mut left := Cut.word
  for c in s.toList do
    if c == ' ' then
      p := { p with gap := p.gap + 1 }
    else
      let flags := props c
      let n := c.toNat
      let span := cells n flags
      let right := cutClass c n flags span
      let hard := span > 0 && width < p.cols + span && !attached left right
      if p.gap > 0 || (!p.body.isEmpty && (canCut left right || hard)) then
        result := result.push p
        p := {}
        left := .word
      p := { body := p.body.push c, cols := p.cols + span }
      if right != .extender then
        left := if left == .region && right == .region then .ideo else right
  if p.gap > 0 || !p.body.isEmpty then result := result.push p
  return result

private def lineText (ps : Array Piece) (lo hi : Nat) : String := Id.run do
  let mut s := ""
  for i in [lo:hi] do
    let p := ps.getD i default
    s := s ++ p.body
    if i+1 < hi && p.gap != 0 then s := s ++ String.ofList (List.replicate p.gap ' ')
  return s

-- Candidate line start i. For a nonfinal line ending at absolute column x,
-- its cost (apart from a per-line constant) is baseCost + (center - x)^2.
-- center = column at start i + width; x > center is infeasible.
private structure Choice where
  index : Nat
  center : Nat
  baseCost : Nat
  since : Nat := 0
  deriving Inhabited

-- Maintain the lower envelope. Two candidates with increasing centers switch
-- order at most once (the difference of their squared costs is linear in x).
-- Keep the earlier start on ties. This avoids a quadratic scan on wide input.
private def insertChoice (q : Array Choice) (c : Choice) : Array Choice :=
  let rec add : Nat → Array Choice → Array Choice
    | 0, a => a.push c
    | fuel+1, a =>
      let b := a.getD (a.size-1) default
      if b.center == c.center then
        if b.baseCost ≤ c.baseCost then a else add fuel a.pop
      else
        let v := c.baseCost + c.center*c.center
        let u := b.baseCost + b.center*b.center
        let cross := if v < u then 0 else (v-u) / (2*(c.center-b.center)) + 1
        let t := min (b.center+1) cross
        if t ≤ b.since then add fuel a.pop else a.push { c with since := t }
  add q.size q

-- best predecessor of each word boundary. Ordinary lines pay squared unused
-- columns; there is no such cost for the final line. A small penalty for a
-- single tiny last word explains e.g. six double-width glyphs splitting 4+2
-- at width 11, but seven glyphs splitting 3+3+1 at width 7.
private def predecessors (width : Nat) (ps : Array Piece) : Array Nat := Id.run do
  let mut q : Array Choice := #[{ index := 0, center := width, baseCost := 0 }]
  let mut costs := #[0]
  let mut back := #[0]
  let mut pos := 0
  let last := ps.size - 1
  for j in [:last] do
    let p := ps.getD j default
    let x := pos + min width p.cols
    let b := q.getD (floorIndex q Choice.since x) default
    let slack := b.center - x
    let v := b.baseCost + 1000 + slack*slack
    back := back.push b.index
    costs := costs.push v
    pos := x + p.gap
    q := insertChoice q { index := j+1, center := pos+width, baseCost := v }
  let mut len := min width (ps.getD last default).cols
  let mut best := costs.getD last 0 + (if len*4 < width then 25 else 0)
  let mut cut := last
  for off in [:last] do
    let j := last - off - 1
    let p := ps.getD j default
    len := len + min width p.cols + p.gap
    if len > width then break
    let v := costs.getD j 0
    if v ≤ best then
      best := v
      cut := j
  return back.push cut

private def wrapLine (width : Nat) (s : String) : List String :=
  if s.utf8ByteSize ≤ width && !s.endsWith " " then [s] else
    let ps := pieces width s
    if ps.isEmpty then [""] else
      let used := ps.foldl (fun n p => n+p.cols+p.gap) 0 - (ps.getD (ps.size-1) default).gap
      if used ≤ width then [if s.endsWith " " then lineText ps 0 ps.size else s] else
        let back := predecessors width ps
        let rec collect : Nat → Nat → List String → List String
          | 0, _, acc => acc
          | fuel+1, hi, acc =>
            if hi == 0 then acc else
              let lo := back.getD hi 0
              collect fuel lo (lineText ps lo hi :: acc)
        collect ps.size ps.size []

/-- Wrap to estimated display columns, without padding or styling the returned
    lines. Even an empty logical line produces one row; an oversized scalar
    occupies a row rather than being dropped. -/
def wrap (width : Nat) (s : String) : List String :=
  let t := if s.contains '\r' then s.replace "\r\n" "\n" else s
  (t.splitOn "\n").flatMap (wrapLine (max 1 width))

end Bartib.Display
