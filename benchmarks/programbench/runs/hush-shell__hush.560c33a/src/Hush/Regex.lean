import Hush.Raw
import LojitaCtx.Posix.Types
namespace Hush.Regex

-- Parsing uses bit-set algebra. Unicode complements are bounded by U+10FFFF.
private def byteRange (lo hi : Nat) : Nat :=
  ((1 <<< (hi + 1 - lo)) - 1) <<< lo

private def singletonMask (n : Nat) : Nat := 1 <<< n
private def universeMask := byteRange 0 255
private def inverse (m : Nat) := universeMask ^^^ m
private def lowerMask := byteRange 97 122
private def upperMask := byteRange 65 90
private def digitMask := byteRange 48 57
private def alphaMask := lowerMask ||| upperMask
private def wordMask := alphaMask ||| digitMask ||| singletonMask 95
private def spaceMask := byteRange 9 13 ||| singletonMask 32
private def foldMask (m : Nat) : Nat :=
  m ||| ((m &&& upperMask) <<< 32) ||| ((m &&& lowerMask) >>> 32)

-- Inclusive scalar ranges generated from the JS engine's built-in Unicode
-- properties, not from Hush. Word = Alphabetic | M | Nd | Pc | Join_Control.
private def rangesMask (pieces : List String) : Nat :=
  pieces.foldl (init := 0) fun mask row =>
    (row.splitOn " ").foldl (init := mask) fun m entry =>
      match entry.splitOn ":" with
      | [a, b] => m ||| byteRange (a.toNat?.getD 0) (b.toNat?.getD 0)
      | [a] => m ||| singletonMask (a.toNat?.getD 0)
      | _ => m

private def uDigit : Nat := rangesMask [
  "48:57 1632:1641 1776:1785 1984:1993 2406:2415 2534:2543 2662:2671 2790:2799 2918:2927 3046:3055 3174:3183 3302:3311 3430:3439 3558:3567 3664:3673 3792:3801 3872:3881 4160:4169 4240:4249 6112:6121",
  "6160:6169 6470:6479 6608:6617 6784:6793 6800:6809 6992:7001 7088:7097 7232:7241 7248:7257 42528:42537 43216:43225 43264:43273 43472:43481 43504:43513 43600:43609 44016:44025 65296:65305 66720:66729 68912:68921 68928:68937",
  "69734:69743 69872:69881 69942:69951 70096:70105 70384:70393 70736:70745 70864:70873 71248:71257 71360:71369 71376:71395 71472:71481 71904:71913 72016:72025 72688:72697 72784:72793 73040:73049 73120:73129 73184:73193 73552:73561 90416:90425",
  "92768:92777 92864:92873 93008:93017 93552:93561 118000:118009 120782:120831 123200:123209 123632:123641 124144:124153 124401:124410 125264:125273 130032:130041"]

private def uSpace : Nat := rangesMask [
  "9:13 32 133 160 5760 8192:8202 8232:8233 8239 8287 12288"]

private def uWord : Nat := rangesMask [
  "48:57 65:90 95 97:122 170 181 186 192:214 216:246 248:705 710:721 736:740 748 750 768:884 886:887 890:893 895 902 904:906",
  "908 910:929 931:1013 1015:1153 1155:1327 1329:1366 1369 1376:1416 1425:1469 1471 1473:1474 1476:1477 1479 1488:1514 1519:1522 1552:1562 1568:1641 1646:1747 1749:1756 1759:1768",
  "1770:1788 1791 1808:1866 1869:1969 1984:2037 2042 2045 2048:2093 2112:2139 2144:2154 2160:2183 2185:2191 2199:2273 2275:2403 2406:2415 2417:2435 2437:2444 2447:2448 2451:2472 2474:2480",
  "2482 2486:2489 2492:2500 2503:2504 2507:2510 2519 2524:2525 2527:2531 2534:2545 2556 2558 2561:2563 2565:2570 2575:2576 2579:2600 2602:2608 2610:2611 2613:2614 2616:2617 2620",
  "2622:2626 2631:2632 2635:2637 2641 2649:2652 2654 2662:2677 2689:2691 2693:2701 2703:2705 2707:2728 2730:2736 2738:2739 2741:2745 2748:2757 2759:2761 2763:2765 2768 2784:2787 2790:2799",
  "2809:2815 2817:2819 2821:2828 2831:2832 2835:2856 2858:2864 2866:2867 2869:2873 2876:2884 2887:2888 2891:2893 2901:2903 2908:2909 2911:2915 2918:2927 2929 2946:2947 2949:2954 2958:2960 2962:2965",
  "2969:2970 2972 2974:2975 2979:2980 2984:2986 2990:3001 3006:3010 3014:3016 3018:3021 3024 3031 3046:3055 3072:3084 3086:3088 3090:3112 3114:3129 3132:3140 3142:3144 3146:3149 3157:3158",
  "3160:3162 3164:3165 3168:3171 3174:3183 3200:3203 3205:3212 3214:3216 3218:3240 3242:3251 3253:3257 3260:3268 3270:3272 3274:3277 3285:3286 3292:3294 3296:3299 3302:3311 3313:3315 3328:3340 3342:3344",
  "3346:3396 3398:3400 3402:3406 3412:3415 3423:3427 3430:3439 3450:3455 3457:3459 3461:3478 3482:3505 3507:3515 3517 3520:3526 3530 3535:3540 3542 3544:3551 3558:3567 3570:3571 3585:3642",
  "3648:3662 3664:3673 3713:3714 3716 3718:3722 3724:3747 3749 3751:3773 3776:3780 3782 3784:3790 3792:3801 3804:3807 3840 3864:3865 3872:3881 3893 3895 3897 3902:3911",
  "3913:3948 3953:3972 3974:3991 3993:4028 4038 4096:4169 4176:4253 4256:4293 4295 4301 4304:4346 4348:4680 4682:4685 4688:4694 4696 4698:4701 4704:4744 4746:4749 4752:4784 4786:4789",
  "4792:4798 4800 4802:4805 4808:4822 4824:4880 4882:4885 4888:4954 4957:4959 4992:5007 5024:5109 5112:5117 5121:5740 5743:5759 5761:5786 5792:5866 5870:5880 5888:5909 5919:5940 5952:5971 5984:5996",
  "5998:6000 6002:6003 6016:6099 6103 6108:6109 6112:6121 6155:6157 6159:6169 6176:6264 6272:6314 6320:6389 6400:6430 6432:6443 6448:6459 6470:6509 6512:6516 6528:6571 6576:6601 6608:6617 6656:6683",
  "6688:6750 6752:6780 6783:6793 6800:6809 6823 6832:6877 6880:6891 6912:6988 6992:7001 7019:7027 7040:7155 7168:7223 7232:7241 7245:7293 7296:7306 7312:7354 7357:7359 7376:7378 7380:7418 7424:7957",
  "7960:7965 7968:8005 8008:8013 8016:8023 8025 8027 8029 8031:8061 8064:8116 8118:8124 8126 8130:8132 8134:8140 8144:8147 8150:8155 8160:8172 8178:8180 8182:8188 8204:8205 8255:8256",
  "8276 8305 8319 8336:8348 8400:8432 8450 8455 8458:8467 8469 8473:8477 8484 8486 8488 8490:8493 8495:8505 8508:8511 8517:8521 8526 8544:8584 9398:9449",
  "11264:11492 11499:11507 11520:11557 11559 11565 11568:11623 11631 11647:11670 11680:11686 11688:11694 11696:11702 11704:11710 11712:11718 11720:11726 11728:11734 11736:11742 11744:11775 11823 12293:12295 12321:12335",
  "12337:12341 12344:12348 12353:12438 12441:12442 12445:12447 12449:12538 12540:12543 12549:12591 12593:12686 12704:12735 12784:12799 13312:19903 19968:42124 42192:42237 42240:42508 42512:42539 42560:42610 42612:42621 42623:42737 42775:42783",
  "42786:42888 42891:42972 42993:43047 43052 43072:43123 43136:43205 43216:43225 43232:43255 43259 43261:43309 43312:43347 43360:43388 43392:43456 43471:43481 43488:43518 43520:43574 43584:43597 43600:43609 43616:43638 43642:43714",
  "43739:43741 43744:43759 43762:43766 43777:43782 43785:43790 43793:43798 43808:43814 43816:43822 43824:43866 43868:43881 43888:44010 44012:44013 44016:44025 44032:55203 55216:55238 55243:55291 63744:64109 64112:64217 64256:64262 64275:64279",
  "64285:64296 64298:64310 64312:64316 64318 64320:64321 64323:64324 64326:64433 64467:64829 64848:64911 64914:64967 65008:65019 65024:65039 65056:65071 65075:65076 65101:65103 65136:65140 65142:65276 65296:65305 65313:65338 65343",
  "65345:65370 65382:65470 65474:65479 65482:65487 65490:65495 65498:65500 65536:65547 65549:65574 65576:65594 65596:65597 65599:65613 65616:65629 65664:65786 65856:65908 66045 66176:66204 66208:66256 66272 66304:66335 66349:66378",
  "66384:66426 66432:66461 66464:66499 66504:66511 66513:66517 66560:66717 66720:66729 66736:66771 66776:66811 66816:66855 66864:66915 66928:66938 66940:66954 66956:66962 66964:66965 66967:66977 66979:66993 66995:67001 67003:67004 67008:67059",
  "67072:67382 67392:67413 67424:67431 67456:67461 67463:67504 67506:67514 67584:67589 67592 67594:67637 67639:67640 67644 67647:67669 67680:67702 67712:67742 67808:67826 67828:67829 67840:67861 67872:67897 67904:67929 67968:68023",
  "68030:68031 68096:68099 68101:68102 68108:68115 68117:68119 68121:68149 68152:68154 68159 68192:68220 68224:68252 68288:68295 68297:68326 68352:68405 68416:68437 68448:68466 68480:68497 68608:68680 68736:68786 68800:68850 68864:68903",
  "68912:68921 68928:68965 68969:68973 68975:68997 69248:69289 69291:69292 69296:69297 69314:69319 69370:69404 69415 69424:69456 69488:69509 69552:69572 69600:69622 69632:69702 69734:69749 69759:69818 69826 69840:69864 69872:69881",
  "69888:69940 69942:69951 69956:69959 69968:70003 70006 70016:70084 70089:70092 70094:70106 70108 70144:70161 70163:70199 70206:70209 70272:70278 70280 70282:70285 70287:70301 70303:70312 70320:70378 70384:70393 70400:70403",
  "70405:70412 70415:70416 70419:70440 70442:70448 70450:70451 70453:70457 70459:70468 70471:70472 70475:70477 70480 70487 70493:70499 70502:70508 70512:70516 70528:70537 70539 70542 70544:70581 70583:70592 70594",
  "70597 70599:70602 70604:70611 70625:70626 70656:70730 70736:70745 70750:70753 70784:70853 70855 70864:70873 71040:71093 71096:71104 71128:71133 71168:71232 71236 71248:71257 71296:71352 71360:71369 71376:71395 71424:71450",
  "71453:71467 71472:71481 71488:71494 71680:71738 71840:71913 71935:71942 71945 71948:71955 71957:71958 71960:71989 71991:71992 71995:72003 72016:72025 72096:72103 72106:72151 72154:72161 72163:72164 72192:72254 72263 72272:72345",
  "72349 72368:72440 72544:72551 72640:72672 72688:72697 72704:72712 72714:72758 72760:72768 72784:72793 72818:72847 72850:72871 72873:72886 72960:72966 72968:72969 72971:73014 73018 73020:73021 73023:73031 73040:73049 73056:73061",
  "73063:73064 73066:73102 73104:73105 73107:73112 73120:73129 73136:73179 73184:73193 73440:73462 73472:73488 73490:73530 73534:73538 73552:73562 73648 73728:74649 74752:74862 74880:75075 77712:77808 77824:78895 78912:78933 78944:82938",
  "82944:83526 90368:90425 92160:92728 92736:92766 92768:92777 92784:92862 92864:92873 92880:92909 92912:92916 92928:92982 92992:92995 93008:93017 93027:93047 93053:93071 93504:93548 93552:93561 93760:93823 93856:93880 93883:93907 93952:94026",
  "94031:94087 94095:94111 94176:94177 94179:94180 94192:94198 94208:101589 101631:101662 101760:101874 110576:110579 110581:110587 110589:110590 110592:110882 110898 110928:110930 110933 110948:110951 110960:111355 113664:113770 113776:113788 113792:113800",
  "113808:113817 113821:113822 118000:118009 118528:118573 118576:118598 119141:119145 119149:119154 119163:119170 119173:119179 119210:119213 119362:119364 119808:119892 119894:119964 119966:119967 119970 119973:119974 119977:119980 119982:119993 119995 119997:120003",
  "120005:120069 120071:120074 120077:120084 120086:120092 120094:120121 120123:120126 120128:120132 120134 120138:120144 120146:120485 120488:120512 120514:120538 120540:120570 120572:120596 120598:120628 120630:120654 120656:120686 120688:120712 120714:120744 120746:120770",
  "120772:120779 120782:120831 121344:121398 121403:121452 121461 121476 121499:121503 121505:121519 122624:122654 122661:122666 122880:122886 122888:122904 122907:122913 122915:122916 122918:122922 122928:122989 123023 123136:123180 123184:123197 123200:123209",
  "123214 123536:123566 123584:123641 124112:124153 124368:124410 124608:124638 124640:124661 124670:124671 124896:124902 124904:124907 124909:124910 124912:124926 124928:125124 125136:125142 125184:125259 125264:125273 126464:126467 126469:126495 126497:126498 126500",
  "126503 126505:126514 126516:126519 126521 126523 126530 126535 126537 126539 126541:126543 126545:126546 126548 126551 126553 126555 126557 126559 126561:126562 126564 126567:126570",
  "126572:126578 126580:126583 126585:126588 126590 126592:126601 126603:126619 126625:126627 126629:126633 126635:126651 127280:127305 127312:127337 127344:127369 130032:130041 131072:173791 173824:178205 178208:183981 183984:191456 191472:192093 194560:195101 196608:201546",
  "201552:210041 917760:917999"]

private structure Flags where
  unicode : Bool := true
  verbose : Bool := false
  icase : Bool := false
  multi : Bool := false
  dotLF : Bool := false
  swapGreed : Bool := false
  deriving Inhabited

private def caseMask (f : Flags) (m : Nat) := if f.icase then foldMask m else m

private def domain (f : Flags) := if f.unicode then byteRange 0 0x10ffff else universeMask
private def negateMask (f : Flags) (m : Nat) := domain f ^^^ m

-- Compile large parser masks into shared subtrees with at most 256 bits per
-- leaf. Membership never shifts a million-bit integer in the VM's hot loop.
private inductive RuneMask where
  | bits (m : Nat)
  | initial (bound : Nat)
  | branch (cut : Nat) (low high : RuneMask)
  deriving Inhabited, Repr

private def packRunes : Nat → Nat → RuneMask
  | 0, m => .bits m
  | d+1, m =>
    if m ≤ universeMask then .bits m else
      let half := 256 <<< d
      let hi := m >>> half
      if hi == 0 then packRunes d m else
        let ones := (1 <<< half) - 1
        let lo := m &&& ones
        if hi == ones && lo == ones then .initial (2*half)
        else .branch half (packRunes d lo) (packRunes d hi)

private def RuneMask.has : RuneMask → Nat → Bool
  | .bits m, n => m.testBit n
  | .initial b, n => n < b
  | .branch b l r, n => if n < b then l.has n else r.has (n-b)

private def allScalars := byteRange 0 0x10ffff
private def dotScalars := allScalars ^^^ singletonMask 10
private def runeWord := packRunes 13 uWord
private def prepared (m : Nat) : RuneMask :=
  if m == uWord then runeWord
  else if m == uDigit then packRunes 13 uDigit
  else if m == uSpace then packRunes 13 uSpace
  else if m == dotScalars then packRunes 13 dotScalars
  else if m == allScalars then .initial 0x110000
  else packRunes 13 m

private inductive Guard where
  | beginText | endText | beginLine | endLine | word | notWord | uword | unotWord
  deriving Inhabited, Repr

private inductive Expr where
  | empty
  | bytes (mask : Nat)
  | scalar (mask : RuneMask)
  | guard (g : Guard)
  | cat (left right : Expr)
  | alt (left right : Expr)
  | rep (body : Expr) (least : Nat) (most : Option Nat) (greedy : Bool)
  | group (id : Nat) (body : Expr)
  deriving Inhabited

private def setExpr (f : Flags) (m : Nat) : Expr :=
  if !f.unicode || m < (1 <<< 128) then .bytes m else .scalar (prepared m)

private def litByte (f : Flags) (n : Nat) : Expr :=
  .bytes (caseMask f (singletonMask n))

private def litChar (f : Flags) (c : Char) : Expr :=
  if c.toNat < 128 then litByte f c.toNat else
    match (String.singleton c).toUTF8.data.toList with
    | [] => .empty
    | b :: bs => bs.foldl (fun e v => .cat e (litByte f v.toNat)) (litByte f b.toNat)

private structure Fault where
  pos : Nat
  reason : String
  width : Nat

private def diagnostic (pattern : String) (e : Fault) : String :=
  "regex parse error:\n    " ++ pattern ++ "\n    " ++
  String.ofList (List.replicate e.pos ' ') ++ String.ofList (List.replicate e.width '^') ++ "\nerror: " ++ e.reason

private structure Reader where
  rest : List Char
  fuel : Nat
  pos : Nat := 0
  groups : Nat := 0
  names : List (String × Nat) := []

private abbrev PM := StateT Reader (Except Fault)

private def bad (pos : Nat) (reason : String) : PM α := throw (⟨pos, reason, 1⟩ : Fault)

private def spanError (pos stop : Nat) (reason : String) : PM α :=
  throw (⟨pos, reason, max 1 (stop-pos)⟩ : Fault)

private def caseError := "Unicode-aware case insensitivity matching is not available (make sure the unicode-case feature is enabled)"

private def peek : PM (Option Char) := do return (← get).rest.head?
private def pop : PM (Option Char) := do
  let s ← get
  match s.rest with
  | [] => return none
  | c :: cs => set {s with pos := s.pos + 1, rest := cs}; return some c

private def eat (c : Char) : PM Bool := do
  if (← peek) == some c then
    let _ ← pop
    return true
  return false

private def skip (n : Nat) : PM Unit := modify fun s => {s with rest := s.rest.drop n, pos := s.pos + n}

private def layout (f : Flags) : PM Unit := do
  if f.verbose then
    let rec loop : Nat → PM Unit
      | 0 => pure ()
      | k+1 => do
        let cs := (← get).rest.takeWhile (fun c => uSpace.testBit c.toNat)
        skip cs.length
        if ← eat '#' then
          skip ((← get).rest.takeWhile (· != '\n')).length
          loop k
    loop (← get).fuel

private def asciiLetter (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

private def identInit (c : Char) : Bool := asciiLetter c || c == '_'
private def identChar (c : Char) : Bool := identInit c || c.isDigit

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def fixedHex (pos : Nat) : Nat → Nat → PM Nat
  | 0, acc => pure acc
  | n+1, acc => do
    let some c ← pop | bad pos "incomplete hexadecimal escape"
    let some d := hexDigit c | bad pos "invalid hexadecimal digit"
    fixedHex pos n (16 * acc + d)

private def bracedHex (pos : Nat) : Nat → Nat → Bool → PM Nat
  | 0, _, _ => bad pos "unclosed hexadecimal escape"
  | k+1, acc, any => do
    let some c ← pop | bad pos "unclosed hexadecimal escape"
    if c == '}' && any then return acc
    let some d := hexDigit c | bad pos "invalid hexadecimal digit"
    let v := 16 * acc + d
    if v > 0x10ffff then bad pos "invalid Unicode scalar value"
    else bracedHex pos k v true

private inductive Esc where
  | byte (n : Nat)
  | scalar (c : Char)
  | mask (m : Nat)
  | guard (g : Guard)

private def escape (f : Flags) (pos : Nat) : PM Esc := do
  let some c ← pop | bad pos "incomplete escape sequence"
  match c with
  | 'd' => return .mask (if f.unicode then uDigit else digitMask)
  | 'D' => return .mask (negateMask f (if f.unicode then uDigit else digitMask))
  | 'w' => return .mask (if f.unicode then uWord else wordMask)
  | 'W' => return .mask (negateMask f (if f.unicode then uWord else wordMask))
  | 's' => return .mask (if f.unicode then uSpace else spaceMask)
  | 'S' => return .mask (negateMask f (if f.unicode then uSpace else spaceMask))
  | 'A' => return .guard .beginText
  | 'z' => return .guard .endText
  | 'b' => return .guard (if f.unicode then .uword else .word)
  | 'B' => return .guard (if f.unicode then .unotWord else .notWord)
  | 'a' => return .byte 7
  | 'f' => return .byte 12
  | 't' => return .byte 9
  | 'n' => return .byte 10
  | 'r' => return .byte 13
  | 'v' => return .byte 11
  | 'x' | 'u' | 'U' =>
    if ← eat '{' then
      let n ← bracedHex pos (← get).fuel 0 false
      if 0xd800 ≤ n && n ≤ 0xdfff then bad pos "invalid Unicode scalar value"
      else return .scalar (Char.ofNat n)
    else
      let n ← fixedHex pos (if c == 'x' then 2 else if c == 'u' then 4 else 8) 0
      if c == 'x' then return if f.unicode then .scalar (Char.ofNat n) else .byte n
      if (0xd800 ≤ n && n ≤ 0xdfff) || n > 0x10ffff then bad pos "invalid Unicode scalar value"
      else return .scalar (Char.ofNat n)
  | 'p' | 'P' =>
    if ← eat '{' then
      let name := (← get).rest.takeWhile (· != '}')
      skip name.length
      let _ ← eat '}'
    else
      let _ ← pop
    spanError pos (← get).pos "Unicode property not found"
  | _ =>
    if c.isDigit then spanError pos (← get).pos "backreferences are not supported"
    else if asciiLetter c then spanError pos (← get).pos "unrecognized escape sequence"
    else return .scalar c

private def checkedLit (f : Flags) (pos : Nat) (c : Char) : PM Expr := do
  if !f.unicode && c.toNat ≥ 128 then spanError pos (← get).pos "Unicode not allowed here"
  else if f.unicode && f.icase then spanError pos (← get).pos caseError
  else pure (litChar f c)

private def escExpr (f : Flags) (pos : Nat) : Esc → PM Expr
  | .byte n => do
    if f.unicode && f.icase then spanError pos (← get).pos caseError else pure (litByte f n)
  | .scalar c => checkedLit f pos c
  | .mask m => pure (setExpr f m)
  | .guard g => pure (.guard g)

private def posixMask : String → Option Nat
  | "alpha" => some alphaMask
  | "alnum" => some (alphaMask ||| digitMask)
  | "ascii" => some (byteRange 0 127)
  | "blank" => some (singletonMask 9 ||| singletonMask 32)
  | "cntrl" => some (byteRange 0 31 ||| singletonMask 127)
  | "digit" => some digitMask
  | "graph" => some (byteRange 33 126)
  | "lower" => some lowerMask
  | "print" => some (byteRange 32 126)
  | "punct" => some (byteRange 33 126 &&& inverse (alphaMask ||| digitMask))
  | "space" => some spaceMask
  | "upper" => some upperMask
  | "word" => some wordMask
  | "xdigit" => some (digitMask ||| byteRange 65 70 ||| byteRange 97 102)
  | _ => none

-- Range endpoints must be singleton atoms, not shorthands or named classes.
private structure ClassPart where
  mask : Nat
  byte : Option Nat

private def charPart (f : Flags) (pos : Nat) (c : Char) : PM ClassPart :=
  if f.unicode || c.toNat < 128 then pure ⟨singletonMask c.toNat, some c.toNat⟩
  else bad pos "Unicode not allowed here"

private def classPart (startPos : Nat) (f : Flags) : PM ClassPart := do
  let pos := (← get).pos
  let some c ← pop | bad startPos "unclosed character class"
  if c == '\\' then
    match ← escape f pos with
    | .byte n => return ⟨singletonMask n, some n⟩
    | .scalar ch => charPart f pos ch
    | .mask m => return ⟨m, none⟩
    | .guard _ => bad pos "assertion is not allowed in a character class"
  else if c == '[' then
    if !(← eat ':') then return ← bad pos "invalid character class range endpoint"
    let neg ← eat '^'
    let name := (← get).rest.takeWhile asciiLetter
    skip name.length
    if !(← eat ':') || !(← eat ']') then bad pos "invalid named character class"
    else
      let some m := posixMask (String.ofList name) | bad pos "unrecognized named character class"
      let folded := caseMask f m
      return ⟨if neg then negateMask f folded else folded, none⟩
  else charPart f pos c

private inductive SetOp where
  | inter | diff | symDiff

private def setOp? : List Char → Option SetOp
  | '&' :: '&' :: _ => some .inter
  | '-' :: '-' :: _ => some .diff
  | '~' :: '~' :: _ => some .symDiff
  | _ => none

-- Union binds tighter than the three (left-associative) binary operations.
-- Keep a stack for nested classes and fold negation only at the closing ']'.
private structure Bracket where
  pos : Nat
  neg : Bool
  lhs : Option (Nat × SetOp) := none
  unionMask : Nat := 0
  hasItem : Bool := false

private def Bracket.value (c : Bracket) (f : Flags) : Nat :=
  match c.lhs with
  | none => c.unionMask
  | some (l, .inter) => l &&& c.unionMask
  | some (l, .diff) => l &&& negateMask f c.unionMask
  | some (l, .symDiff) => l ^^^ c.unionMask

private def insertPart (f : Flags) (c : Bracket) (startPos : Nat) (a : ClassPart) : PM Bracket := do
  layout f
  let saved ← get
  let mut m := a.mask
  match saved.rest with
  | '-' :: '-' :: _ => pure ()
  | '-' :: _ =>
    skip 1
    layout f
    if (← peek).any (· != ']') then
      let b ← classPart c.pos f
      let some lo := a.byte | bad c.pos "invalid character class range"
      let some hi := b.byte | bad c.pos "invalid character class range"
      if hi < lo then return ← spanError startPos (← get).pos "invalid character class range, the start must be <= the end"
      m := byteRange lo hi
    else set saved
  | _ => pure ()
  return {c with unionMask := c.unionMask ||| caseMask f m, hasItem := true}

private def classLoop (f : Flags) : Nat → Bracket → List Bracket → PM Expr
  | 0, c, _ => bad c.pos "unclosed character class"
  | k+1, c, parents => do
    layout f
    let rest := (← get).rest
    if rest.isEmpty then return ← bad c.pos "unclosed character class"
    if rest.head? == some ']' && (c.hasItem || c.lhs.isSome) then
      if !c.hasItem then return ← bad c.pos "missing character class operand"
      skip 1
      let m := if c.neg then negateMask f (c.value f) else c.value f
      match parents with
      | [] =>
        if f.unicode && f.icase then spanError c.pos (← get).pos caseError else pure (setExpr f m)
      | p :: ps => classLoop f k (← insertPart f p c.pos ⟨m, none⟩) ps
    else if let some op := setOp? rest then
      if !c.hasItem then return ← bad c.pos "missing character class operand"
      skip 2
      classLoop f k {c with lhs := some (c.value f, op), unionMask := 0, hasItem := false} parents
    else
      match rest with
      | '[' :: ':' :: _ =>
        let startPos := (← get).pos
        let a ← classPart c.pos f
        classLoop f k (← insertPart f c startPos a) parents
      | '[' :: _ =>
        let pos := (← get).pos
        skip 1
        layout f
        let neg ← eat '^'
        classLoop f k {pos, neg} (c :: parents)
      | _ =>
        let startPos := (← get).pos
        let a ← classPart c.pos f
        classLoop f k (← insertPart f c startPos a) parents

private def parseClass (pos : Nat) (f : Flags) : PM Expr := do
  layout f
  let neg ← eat '^'
  classLoop f (← get).fuel {pos, neg} []

-- A frame holds one group. The most recent atom stays accessible for a quantifier.
private structure Frame where
  flags : Flags := {}
  terms : List Expr := []
  alts : List Expr := []
  deriving Inhabited

private def Frame.add (f : Frame) (e : Expr) : Frame :=
  {f with terms := e :: f.terms}

private def termSeq : List Expr → Expr
  | [] => .empty
  | x :: xs => xs.foldl (fun e t => .cat t e) x

private def Frame.close (f : Frame) : Expr :=
  f.alts.foldl (fun e a => .alt a e) (termSeq f.terms)

private structure Parent where
  frame : Frame
  cap : Option Nat
  pos : Nat

private def allocCap (name : Option String) (pos : Nat) : PM Nat := do
  let s ← get
  let id := s.groups + 1
  if let some n := name then
    if s.names.any (fun p => p.1 == n) then bad pos "duplicate capture group name"
    else set {s with groups := id, names := (n, id) :: s.names}
  else set {s with groups := id}
  return id

private inductive OpenGroup where
  | flags (f : Flags)
  | scope (f : Flags) (cap : Option Nat)

private def flagLoop (pos : Nat) : Nat → Flags → Bool → Bool → PM OpenGroup
  | 0, _, _, _ => bad pos "unclosed group"
  | k+1, f, enable, any => do
    let some c ← pop | bad pos "unclosed group"
    match c with
    | 'i' => flagLoop pos k {f with icase := enable} enable true
    | 'm' => flagLoop pos k {f with multi := enable} enable true
    | 's' => flagLoop pos k {f with dotLF := enable} enable true
    | 'u' => flagLoop pos k {f with unicode := enable} enable true
    | 'x' => flagLoop pos k {f with verbose := enable} enable true
    | 'U' => flagLoop pos k {f with swapGreed := enable} enable true
    | '-' =>
      if enable then flagLoop pos k f false false else bad pos "invalid flag group"
    | ')' => if any then return .flags f else bad pos "empty flag group"
    | ':' => if any then return .scope f none else bad pos "empty flag group"
    | _ => bad pos "unrecognized flag or unsupported group"

private def openGroup (pos : Nat) (f : Flags) : PM OpenGroup := do
  if !(← eat '?') then return .scope f (some (← allocCap none pos))
  match (← get).rest with
  | '=' :: _ | '!' :: _ => return ← spanError pos (pos+3) "look-around, including look-ahead and look-behind, is not supported"
  | '<' :: '=' :: _ | '<' :: '!' :: _ => return ← spanError pos (pos+4) "look-around, including look-ahead and look-behind, is not supported"
  | _ => pure ()
  if ← eat ':' then return .scope f none
  if (← eat 'P') || (← peek) == some '<' then
    if !(← eat '<') then bad pos "invalid capture group name"
    else
      let cs := (← get).rest.takeWhile (fun c => identChar c || c == '.' || c == '[' || c == ']')
      skip cs.length
      if !(cs.head?.any identInit) || !(← eat '>') then bad pos "invalid capture group name"
      else return .scope f (some (← allocCap (some (String.ofList cs)) pos))
  else flagLoop pos (← get).fuel f true false

-- Bound source and expanded instruction work independently. Counts are checked
-- as they are read, before constructing a large integer or unrolling a body.
private def programLimit : Nat := 32768

private def decimal (pos : Nat) : PM Nat := do
  let digits := (← get).rest.takeWhile Char.isDigit
  if digits.isEmpty then bad pos "repetition quantifier expects a valid decimal"
  else
    skip digits.length
    let v := digits.foldl (fun n c => min (programLimit+1) (10*n + (c.toNat - 48))) 0
    if v > programLimit then bad pos "compiled regex exceeds size limit" else return v

private def counts (pos : Nat) (f : Flags) : PM (Nat × Option Nat) := do
  layout f
  let lo ← decimal pos
  layout f
  if ← eat '}' then return (lo, some lo)
  if !(← eat ',') then bad pos "unclosed counted repetition"
  else
    layout f
    if ← eat '}' then return (lo, none)
    let hi ← decimal pos
    layout f
    if !(← eat '}') then bad pos "unclosed counted repetition"
    else if hi < lo then bad pos "invalid repetition count range, the start must be <= the end"
    else return (lo, some hi)

private def scan : Nat → Frame → List Parent → PM Expr
  | 0, _, _ => bad 0 "pattern too large"
  | k+1, f, parents => do
    layout f.flags
    let pos := (← get).pos
    match ← pop with
    | none =>
      match parents with
      | [] => return f.close
      | p :: _ => bad p.pos "unclosed group"
    | some c =>
      match c with
      | '(' =>
        match ← openGroup pos f.flags with
        | .flags newF => scan k {f with flags := newF} parents
        | .scope newF cap => scan k {flags := newF} (⟨f, cap, pos⟩ :: parents)
      | ')' =>
        match parents with
        | [] => bad pos "unopened group"
        | p :: ps =>
          let e := match p.cap with | none => f.close | some n => .group n f.close
          scan k (p.frame.add e) ps
      | '|' => scan k {f with alts := termSeq f.terms :: f.alts, terms := []} parents
      | '*' | '+' | '?' | '{' =>
        let t :: ts := f.terms | bad pos "repetition operator missing expression"
        let (lo, hi) ← match c with
          | '*' => pure (0, none)
          | '+' => pure (1, none)
          | '?' => pure (0, some 1)
          | _ => counts pos f.flags
        layout f.flags
        let lazyMod ← eat '?'
        let g := lazyMod == f.flags.swapGreed
        scan k {f with terms := .rep t lo hi g :: ts} parents
      | _ =>
        let e ← match c with
          | '[' => parseClass pos f.flags
          | '\\' => do escExpr f.flags pos (← escape f.flags pos)
          | '^' => pure (.guard (if f.flags.multi then .beginLine else .beginText))
          | '$' => pure (.guard (if f.flags.multi then .endLine else .endText))
          | '.' =>
            if f.flags.unicode then pure (.scalar (if f.flags.dotLF then .initial 0x110000 else prepared dotScalars))
            else pure (.bytes (if f.flags.dotLF then universeMask else inverse (singletonMask 10)))
          | _ => checkedLit f.flags pos c
        scan k (f.add e) parents

private def parse (pattern : String) : Except String (Expr × Reader) :=
  let chars := pattern.toList
  let fuel := chars.length + 1
  if fuel > programLimit then .error "regex pattern exceeds size limit"
  else ((scan fuel {} []).run {rest := chars, fuel}).mapError (diagnostic pattern)

-- Continuation PCs make concatenation wiring free. An unbounded loop has
-- one backwards edge, patched once; it never recursively calls the matcher.
private inductive Inst where
  | bytes (mask out : Nat)
  | scalar (mask : RuneMask) (out one two three : Nat)
  | guard (g : Guard) (out : Nat)
  | save (slot out : Nat)
  | fork (first second : Nat)
  | accept
  deriving Inhabited, Repr

/-- An immutable, ordered byte NFA. Construct with 'compile'. -/
structure Pattern where
  private mk ::
  private code : Array Inst
  private entry : Nat
  private groups : Nat
  private names : List (String × Nat)
  deriving Repr

-- Account for visits as well as instructions: even an empty counted body
-- cannot cause excessive compiler work by hiding inside nested counts.
private def work : Expr → Nat
  | .empty | .bytes _ | .guard _ => 1
  | .scalar _ => 4
  | .cat a b | .alt a b => min (programLimit + 1) (1 + work a + work b)
  | .group _ b => min (programLimit + 1) (2 + work b)
  | .rep b lo hi _ =>
    min (programLimit + 1) (3 + (hi.getD (max 1 lo)) * (1 + work b))

private abbrev Gen := StateM (Array Inst)

private def emit (i : Inst) : Gen Nat :=
  modifyGet fun a => (a.size, a.push i)

private def choice (greedy : Bool) (body exitPc : Nat) : Inst :=
  if greedy then .fork body exitPc else .fork exitPc body

private def gen (t : Expr) (dest : Nat) : Gen Nat :=
  match t with
  | .empty => pure dest
  | .bytes m => emit (.bytes m dest)
  | .scalar m => do
    let tailMask := byteRange 128 191
    let one ← emit (.bytes tailMask dest)
    let two ← emit (.bytes tailMask one)
    let three ← emit (.bytes tailMask two)
    emit (.scalar m dest one two three)
  | .guard g => emit (.guard g dest)
  | .cat a b => do
    let right ← gen b dest
    gen a right
  | .alt a b => do
    let x ← gen a dest
    let y ← gen b dest
    emit (.fork x y)
  | .group n b => do
    let i := 2*(n-1)
    let closePc ← emit (.save (i+1) dest)
    let inner ← gen b closePc
    emit (.save i inner)
  | .rep b lo hi g => do
    let mut next := dest
    match hi with
    | some n =>
      for _ in [:n-lo] do
        let body ← gen b next
        next ← emit (choice g body dest)
      for _ in [:lo] do
        next ← gen b next
    | none =>
      let back ← emit .accept
      let body ← gen b back
      modify fun a => a.setIfInBounds back (choice g body dest)
      if lo == 0 then
        -- (x+)? rather than a single split: preserves the priority of a
        -- successful empty iteration when x is nullable.
        next ← emit (choice g body dest)
      else
        next := body
        for _ in [:lo-1] do
          next ← gen b next
    return next

/-- Compile a pattern on bytes. By default dot and character classes consume one
UTF-8 scalar; (?-u:...) selects raw bytes. Unicode case folding is unavailable.
Scoped flags also control free spacing, ASCII folding, line anchors, dot and greed.
Both source size and counted-repeat expansion are bounded. -/
def compile (pattern : String) : Except String Pattern := do
  let (t, r) ← parse pattern
  if work t + 1 > programLimit then throw "compiled regex exceeds size limit"
  let (pc, code) := (gen t 0).run #[.accept]
  return ⟨code, pc, r.groups, r.names⟩

-- Byte matches can cut through a UTF-8 scalar. Render ill-formed output
-- lossily, using one replacement character per malformed maximal subpart.
private def charAt (src : ByteArray) (i a : Nat) : Char × Nat :=
  let atN := fun j => ((src[i+j]?).map UInt8.toNat).getD 0
  let cont := fun (x : Nat) => 128 ≤ x && x < 192
  if a < 128 then (Char.ofNat a, 1)
  else if a < 194 || a > 244 then ('�', 1)
  else
    let b := atN 1
    if !cont b || (a == 224 && b < 160) || (a == 237 && b ≥ 160) ||
        (a == 240 && b < 144) || (a == 244 && b ≥ 144) then ('�', 1)
    else if a < 224 then (Char.ofNat ((a-192)*64 + (b-128)), 2)
    else
      let c := atN 2
      if !cont c then ('�', 2)
      else if a < 240 then (Char.ofNat (((a-224)*64 + (b-128))*64 + (c-128)), 3)
      else
        let d := atN 3
        if !cont d then ('�', 3)
        else (Char.ofNat ((((a-240)*64 + (b-128))*64 + (c-128))*64 + (d-128)), 4)

private def scalarAt? (src : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let a ← src[pos]?
  let (c, width) := charAt src pos a.toNat
  if c == '�' && !(a == 239 && width == 3) then none else some (c.toNat, width)

private def wordByte (b : UInt8) : Bool := wordMask.testBit b.toNat

private def scalarBefore? (src : ByteArray) (pos : Nat) : Option Nat :=
  [1, 2, 3, 4].findSome? fun d => do
    if pos < d then none else
      let (n, w) ← scalarAt? src (pos-d)
      if w == d then some n else none

private def allows (g : Guard) (src : ByteArray) (pos : Nat) : Bool :=
  let before := if pos == 0 then none else src[pos-1]?
  let after := src[pos]?
  match g with
  | .beginText => pos == 0
  | .endText => pos == src.size
  | .beginLine => pos == 0 || before == some 10
  | .endLine => pos == src.size || after == some 10
  | .word => before.any wordByte != after.any wordByte
  | .notWord => before.any wordByte == after.any wordByte
  | .uword | .unotWord =>
    let l := scalarBefore? src pos
    let r := (scalarAt? src pos).map Prod.fst
    let dif := l.any runeWord.has != r.any runeWord.has
    match g with
    | .uword => dif
    | _ => !dif && (pos == 0 || l.isSome) && (pos == src.size || r.isSome)

private abbrev Slots := Array (Option Nat)
private structure Thread where
  pc : Nat
  start : Nat
  slots : Slots

private structure Hit where
  start : Nat
  stop : Nat
  slots : Slots

private structure Step where
  next : List Thread
  hit : Option Hit
  marked : Array Nat

-- Process threads in priority order. At a fixed offset the first thread at
-- a PC dominates all later ones: no instruction branches on capture values.
-- The first accept discards lower priorities but keeps earlier consuming paths.
private def advance (p : Pattern) (src : ByteArray) (pos : Nat) (b : Option UInt8) :
    Nat → List Thread → Array Nat → List Thread → Step
  | 0, _, seen, acc => ⟨acc.reverse, none, seen⟩
  | _+1, [], seen, acc => ⟨acc.reverse, none, seen⟩
  | k+1, t :: ts, seen, acc =>
    let epoch := pos + 1
    if (seen[t.pc]?).getD epoch == epoch then advance p src pos b k ts seen acc
    else
      let seen := seen.setIfInBounds t.pc epoch
      match p.code[t.pc]? with
      | none => advance p src pos b k ts seen acc
      | some .accept => ⟨acc.reverse, some ⟨t.start, pos, t.slots⟩, seen⟩
      | some (.bytes m out) =>
        let acc := if b.any (fun c => m.testBit c.toNat) then {t with pc := out} :: acc else acc
        advance p src pos b k ts seen acc
      | some (.scalar m out one two three) =>
        let acc := match scalarAt? src pos with
          | none => acc
          | some (n, width) =>
            if m.has n then
              let pc := if width == 1 then out else if width == 2 then one else if width == 3 then two else three
              {t with pc} :: acc
            else acc
        advance p src pos b k ts seen acc
      | some (.guard g out) =>
        let ts := if allows g src pos then {t with pc := out} :: ts else ts
        advance p src pos b k ts seen acc
      | some (.save i out) =>
        let slots := t.slots.setIfInBounds i (some pos)
        advance p src pos b k (⟨out, t.start, slots⟩ :: ts) seen acc
      | some (.fork a c) =>
        advance p src pos b k ({t with pc := a} :: {t with pc := c} :: ts) seen acc

private def searchLoop (p : Pattern) (src : ByteArray) (blank : Slots) (anyHit : Bool) :
    Nat → Nat → List Thread → Array Nat → Option Hit → Option Hit
  | 0, _, _, _, best => best
  | k+1, pos, old, marked, best =>
    -- Later start offsets are less preferred than every surviving thread.
    let todo := if best.isSome then old else old ++ [⟨p.entry, pos, blank⟩]
    -- At most |code| incoming consuming threads + one fresh start, and at
    -- most two epsilon successors per visited instruction.
    let res := advance p src pos src[pos]? (3*p.code.size + 2) todo marked []
    let best := res.hit.orElse fun _ => best
    if pos == src.size || (best.isSome && (anyHit || res.next.isEmpty)) then best
    else searchLoop p src blank anyHit k (pos+1) res.next res.marked best

private def findFrom (p : Pattern) (src : ByteArray) (pos : Nat) (blank : Slots)
    (anyHit : Bool := false) : Option Hit :=
  if pos > src.size then none
  else searchLoop p src blank anyHit (src.size - pos + 1) pos [] (Array.replicate p.code.size 0) none

/-- Search anywhere in the UTF-8 bytes of the input (unless constrained by anchors). -/
def isMatch (p : Pattern) (s : String) : Bool :=
  (findFrom p (Hush.Raw.encode s).toByteArray 0 #[] true).isSome

-- Each call to go that continues advances by at least one byte. Suppress
-- an empty match at the preceding match's end, not later empty matches.
private def foldHits (p : Pattern) (src : ByteArray) (blank : Slots)
    (init : α) (f : α → Hit → α) : α :=
  go (src.size+1) 0 none init
where
  go : Nat → Nat → Option Nat → α → α
    | 0, _, _, acc => acc
    | k+1, off, prev, acc =>
      match findFrom p src off blank with
      | none => acc
      | some h =>
        if h.start == h.stop then
          let acc := if prev == some h.stop then acc else f acc h
          go k (h.stop+1) (some h.stop) acc
        else go k h.stop (some h.stop) (f acc h)

private def asText (src : ByteArray) : String := Hush.Raw.decode src.data.toList

/-- Split on nonoverlapping matches, retaining leading, adjacent and trailing empty fields. -/
def split (p : Pattern) (s : String) : List String :=
  let src := (Hush.Raw.encode s).toByteArray
  let (lo, rev) := foldHits p src #[] (0, ([] : List String)) fun (fromPos, fields) h =>
    (h.stop, asText (src.extract fromPos h.start) :: fields)
  (asText (src.extract lo src.size) :: rev).reverse

private inductive Chunk where
  | text (data : ByteArray)
  | capture (id : Nat)

private def resolve (p : Pattern) (name : List Char) : Option Nat :=
  if name.isEmpty then none
  else if name.all Char.isDigit then
    let n := name.foldl (fun n c => min (p.groups+1) (10*n + (c.toNat-48))) 0
    if n ≤ p.groups then some n else none
  else
    let key := String.ofList name
    (p.names.find? (fun v => v.1 == key)).map Prod.snd

private def flushLit (lit : List Char) (rev : List Chunk) : List Chunk :=
  if lit.isEmpty then rev else .text (Hush.Raw.encode (String.ofList lit.reverse)).toByteArray :: rev

private def refChunk (p : Pattern) (name lit : List Char) (rev : List Chunk) : List Chunk :=
  let rev := flushLit lit rev
  match resolve p name with
  | some n => .capture n :: rev
  | none => rev

-- Parse the replacement once. Unbraced names take the longest ASCII
-- identifier (including digits); braces delimit a name and $$ is literal.
private def template (p : Pattern) (s : String) : List Chunk :=
  let cs := s.toList
  go (cs.length+1) cs true [] []
where
  go : Nat → List Char → Bool → List Char → List Chunk → List Chunk
    | 0, _, _, lit, rev | _+1, [], _, lit, rev => (flushLit lit rev).reverse
    | k+1, '$' :: '$' :: cs, brace, lit, rev => go k cs brace ('$' :: lit) rev
    | k+1, '$' :: '{' :: cs, brace, lit, rev =>
      if brace then
        let name := cs.takeWhile (· != '}')
        match cs.drop name.length with
        | '}' :: rest => go k rest brace [] (refChunk p name lit rev)
        | _ => go k cs false ('{' :: '$' :: lit) rev
      else go k cs false ('{' :: '$' :: lit) rev
    | k+1, '$' :: cs, brace, lit, rev =>
      let name := cs.takeWhile identChar
      if name.isEmpty then go k cs brace ('$' :: lit) rev
      else go k (cs.drop name.length) brace [] (refChunk p name lit rev)
    | k+1, c :: cs, brace, lit, rev => go k cs brace (c :: lit) rev

private def bounds (h : Hit) : Nat → Option (Nat × Nat)
  | 0 => some (h.start, h.stop)
  | n+1 => do
    let a ← (h.slots[2*n]?).getD none
    let b ← (h.slots[2*n+1]?).getD none
    return (a, b)

private def expand (src : ByteArray) (h : Hit) (out : ByteArray) (parts : List Chunk) : ByteArray :=
  parts.foldl (init := out) fun acc part =>
    match part with
    | .text data => acc ++ data
    | .capture n =>
      match bounds h n with
      | none => acc
      | some (a,b) => acc ++ src.extract a b

/-- Replace all nonoverlapping matches. $0 is the full match; missing captures expand to empty. -/
def replaceAll (p : Pattern) (s repl : String) : String :=
  let src := (Hush.Raw.encode s).toByteArray
  let parts := template p repl
  let needSlots := parts.any fun | .capture (_+1) => true | _ => false
  let blank := if needSlots then Array.replicate (2*p.groups) none else #[]
  let (lo, out) := foldHits p src blank (0, ByteArray.empty) fun (fromPos, out) h =>
    (h.stop, expand src h (out ++ src.extract fromPos h.start) parts)
  asText (out ++ src.extract lo src.size)

end Hush.Regex

