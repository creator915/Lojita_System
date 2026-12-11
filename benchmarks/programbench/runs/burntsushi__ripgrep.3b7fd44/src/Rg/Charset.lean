import LojitaCtx.Posix.Types
import Rg.Types
import Rg.Labels
import Rg.PageSj
import Rg.PageJp
import Rg.PageJpMore
import Rg.PageCn
import Rg.PageKr
import Rg.PageBig
namespace Rg.Charset
open LojitaCtx.Posix Rg.Types

def bad := Char.ofNat 0xfffd
def utf (cs : List Char) := b (String.ofList cs)
def cleanUtfLoop : Bytes → Nat → Nat → Nat → Nat → List Char → Bytes
  | [], left, _, _, _, rev => utf (if left == 0 then rev.reverse else (bad :: rev).reverse)
  | x :: xs, left, acc, lo, hi, rev =>
    let n := x.toNat
    if left != 0 && n >= lo && n <= hi then
      let v := acc * 64 + n - 128
      if left == 1 then cleanUtfLoop xs 0 0 0 0 (Char.ofNat v :: rev)
      else cleanUtfLoop xs (left-1) v 128 191 rev
    else
      let r := if left == 0 then rev else bad :: rev
      if n < 128 then cleanUtfLoop xs 0 0 0 0 (Char.ofNat n :: r)
      else if 194 <= n && n <= 223 then cleanUtfLoop xs 1 (n-192) 128 191 r
      else if 224 <= n && n <= 239 then cleanUtfLoop xs 2 (n-224) (if n == 224 then 160 else 128) (if n == 237 then 159 else 191) r
      else if 240 <= n && n <= 244 then cleanUtfLoop xs 3 (n-240) (if n == 240 then 144 else 128) (if n == 244 then 143 else 191) r
      else cleanUtfLoop xs 0 0 0 0 (bad :: r)

def cleanUtf (bs : Bytes) := cleanUtfLoop bs 0 0 0 0 []

inductive East where | sj | jp | cn | kr | big
 deriving Inhabited

def tableAt (tbl : Array Char) (l t startL startT endT : Nat) : Char :=
  if l < startL || t < startT || t > endT then bad
  else tbl[(l-startL)*(endT-startT+1)+t-startT]?.getD bad

def pairChar (e : East) (l t : Nat) : Char :=
  match e with
  | .sj => tableAt PageSj.values l t 129 64 252
  | .jp => tableAt PageJp.values l t 161 161 254
  | .cn => tableAt PageCn.values l t 129 64 254
  | .kr => tableAt PageKr.values l t 129 65 254
  | .big => tableAt PageBig.values l t 129 64 254

def gbRuns : List (Nat × Nat) := [(39394,65510),(39265,65375),(39116,65132),(39115,65127),(39114,65112),(39113,65107),(39109,65093),(39108,65074),(38078,64042),(38076,64037),(38075,64034),(38069,64025),(38066,64021),(38065,64018),(38064,64016),(38038,63986),(38029,63976),(37948,63894),(37921,63866),(37845,63789),(33550,59493),(33536,59478),(33520,59460),(33513,59452),(33505,59443),(33501,59437),(33497,59431),(33490,59423),(33485,59417),(33484,59413),(33471,59367),(33470,59336),(33469,59244),(19043,40870),(18962,19887),(18814,19738),(18703,19620),(18664,19576),(17961,18872),(17939,18848),(17936,18844),(17916,18823),(17915,18820),(17911,18814),(17909,18811),(17859,18760),(17418,18318),(17402,18301),(17320,18218),(17315,18212),(17122,18018),(17102,17997),(16729,17623),(16481,17374),(16438,17330),(16434,17325),(16318,17208),(15847,16736),(15583,16471),(14698,15585),(14585,15471),(14298,15183),(14080,14964),(13933,14816),(13919,14801),(13823,14703),(13738,14617),(12973,13851),(12962,13839),(12851,13727),(12553,13428),(12510,13384),(12397,13270),(12395,13267),(12393,13263),(12384,13253),(12350,13218),(12348,13215),(12336,13200),(12102,12964),(11989,12850),(11982,12842),(11736,12586),(11730,12543),(11725,12535),(11723,12447),(11716,12436),(11714,12351),(11694,12330),(11692,12319),(11687,12312),(11686,12292),(11682,12284),(11389,11979),(11375,11964),(11372,11960),(11370,11956),(11366,11951),(11363,11947),(11361,11944),(11346,11928),(11336,11917),(11334,11913),(11331,11909),(11329,11906),(9219,9795),(9218,9793),(9164,9738),(9162,9735),(9131,9702),(9113,9680),(9111,9676),(9108,9672),(9100,9662),(9092,9652),(9076,9634),(9066,9622),(9063,9616),(9050,9588),(9046,9548),(8946,9372),(8936,9322),(8603,8979),(8521,8896),(8496,8870),(8485,8858),(8482,8854),(8445,8816),(8439,8808),(8437,8802),(8424,8787),(8419,8781),(8416,8777),(8406,8766),(8401,8760),(8396,8751),(8394,8748),(8393,8742),(8392,8740),(8390,8737),(8388,8731),(8384,8726),(8381,8722),(8380,8720),(8374,8713),(8264,8602),(8262,8596),(8240,8570),(8236,8556),(8174,8482),(8164,8471),(8152,8458),(8149,8454),(8148,8452),(8062,8365),(7950,8252),(7945,8246),(7944,8244),(7943,8241),(7934,8231),(7927,8222),(7925,8218),(7924,8215),(7922,8209),(7458,7744),(7457,59335),(820,1106),(819,1104),(805,1026),(750,970),(749,962),(742,938),(741,930),(558,730),(545,716),(544,712),(443,610),(428,594),(341,506),(313,477),(312,475),(311,473),(310,471),(309,469),(308,467),(307,465),(306,463),(208,364),(179,334),(175,329),(172,325),(148,300),(133,284),(126,276),(109,258),(105,253),(104,251),(103,248),(100,244),(96,238),(95,235),(89,226),(81,216),(50,184),(45,178),(38,169),(36,165),(0,128)]
def gbChar (n : Nat) : Char :=
  if n >= 189000 && n <= 1237575 then Char.ofNat (65536+n-189000)
  else if n >= 39420 then bad
  else match gbRuns.find? (fun x => x.1 <= n) with
    | some (i,c) => Char.ofNat (c+n-i)
    | none => bad

def eastLoop (e : East) : Nat → Bytes → List Char → Bytes
  | 0, _, r => utf r.reverse
  | _+1, [], r => utf r.reverse
  | fuel+1, x :: xs, r =>
    let l := x.toNat
    if l < 128 then eastLoop e fuel xs (Char.ofNat l :: r) else
    let single := match e with
      | .sj => if l == 128 then some (Char.ofNat 128) else if 161 <= l && l <= 223 then some (Char.ofNat (0xff61+l-161))
               else if !(129 <= l && l <= 159 || 224 <= l && l <= 252) then some bad else none
      | .cn => if l == 128 then some (Char.ofNat 0x20ac) else if l == 255 then some bad else none
      | .jp => if !(161 <= l && l <= 254 || l == 142 || l == 143) then some bad else none
      | _ => if l == 128 || l == 255 then some bad else none
    match single with
    | some c => eastLoop e fuel xs (c :: r)
    | none => match xs with
      | [] => utf (bad :: r).reverse
      | y :: ys =>
        let t := y.toNat
        match e with
        | .jp =>
          if l == 143 then
            match ys with
            | z :: zs =>
              if t < 161 || t > 254 then (if t < 128 then eastLoop e fuel xs (bad :: r) else eastLoop e fuel ys (bad :: r))
              else if z < 128 then eastLoop e fuel ys (bad :: r)
              else eastLoop e fuel zs ((tableAt PageJpMore.values t z.toNat 161 161 254) :: r)
            | [] => if t < 128 then eastLoop e fuel xs (bad :: r) else utf (bad :: r).reverse
          else
            let c := if l == 142 then (if 161 <= t && t <= 223 then Char.ofNat (0xff61+t-161) else bad) else pairChar e l t
            if c == bad && t < 128 then eastLoop e fuel xs (bad :: r) else eastLoop e fuel ys (c :: r)
        | .cn =>
          if 48 <= t && t <= 57 then
            match ys with
            | z :: w :: zs =>
              if z >= 129 && z <= 254 && w >= 48 && w <= 57 then
                eastLoop e fuel zs (gbChar ((((l-129)*10+t-48)*126+z.toNat-129)*10+w.toNat-48) :: r)
              else eastLoop e fuel xs (bad :: r)
            | _ => utf (bad :: r).reverse
          else
            let c := pairChar e l t
            if c == bad && t < 128 then eastLoop e fuel xs (bad :: r) else eastLoop e fuel ys (c :: r)
        | .big =>
          if l == 136 && (t == 98 || t == 100 || t == 163 || t == 165) then
            eastLoop e fuel ys ((Char.ofNat (if t == 98 || t == 163 then 0x304 else 0x30c)) ::
              (Char.ofNat (if t < 128 then 0xca else 0xea)) :: r)
          else
            let c := pairChar e l t
            if c == bad && t < 128 then eastLoop e fuel xs (bad :: r) else eastLoop e fuel ys (c :: r)
        | _ =>
          let c := pairChar e l t
          if c == bad && t < 128 then eastLoop e fuel xs (bad :: r) else eastLoop e fuel ys (c :: r)

def jisMode (a b' : UInt8) : Option Nat :=
  if a == 40 then
    if b' == 66 then some 0 else if b' == 74 then some 1 else if b' == 73 then some 2 else none
  else if a == 36 && (b' == 64 || b' == 66) then some 3 else none
def jisLoop : Nat → Bytes → Nat → Bool → List Char → Bytes
  | 0, _, _, _, r => utf r.reverse
  | _+1, [], _, _, r => utf r.reverse
  | fuel+1, x :: xs, m, shifted, r =>
    if x == 27 then match xs with
      | y::z::zs => match jisMode y z with
        | some m' => jisLoop fuel zs m' true (if shifted then bad :: r else r)
        | none => jisLoop fuel xs m false (bad :: r)
      | _ => jisLoop fuel xs m false (bad :: r)
    else if m == 3 then
      if x < 33 || x > 126 then jisLoop fuel xs m false (bad :: r)
      else match xs with
        | [] => utf (bad :: r).reverse
        | y::ys => if y == 27 then jisLoop fuel xs m false (bad :: r)
          else jisLoop fuel ys m false ((pairChar .jp (x.toNat+128) (y.toNat+128)) :: r)
    else
      let c := if m == 2 then (if 33 <= x && x <= 95 then Char.ofNat (0xff61 + x.toNat - 33) else bad)
        else if x >= 128 || x == 14 || x == 15 then bad
        else if m == 1 && x == 92 then '¥' else if m == 1 && x == 126 then '‾' else Char.ofNat x.toNat
      jisLoop fuel xs m false (c :: r)

def decode (basic : Opts → Bytes → Bytes) (o : Opts) (bs : Bytes) : Bytes :=
  let name := match o.pick ["encoding","no-encoding"] with
    | some ("encoding",s) => (Rg.Labels.lookup s).getD "auto"
    | _ => "auto"
  if name == "none" then bs else
  let std := o.put "encoding" name
  match bs with
  | 255 :: 254 :: _ | 254 :: 255 :: _ => basic (o.put "encoding" "auto") bs
  | 239 :: 187 :: 191 :: xs => if name == "auto" then xs else cleanUtf xs
  | _ => match name with
    | "auto" => bs
    | "utf-16le" | "utf-16be" => basic std bs
    | "utf-8" => cleanUtf bs
    | "shift_jis" => eastLoop .sj bs.length bs []
    | "euc-jp" => eastLoop .jp bs.length bs []
    | "iso-2022-jp" => jisLoop bs.length bs 0 false []
    | "gb18030" => eastLoop .cn bs.length bs []
    | "euc-kr" => eastLoop .kr bs.length bs []
    | "big5" => eastLoop .big bs.length bs []
    | _ =>
      if let some chars := Rg.Labels.single name then
        let tbl := chars.toList.toArray
        utf (bs.map fun c => if c < 128 then Char.ofNat c.toNat else tbl[c.toNat-128]?.getD bad)
      else basic std bs

end Rg.Charset
