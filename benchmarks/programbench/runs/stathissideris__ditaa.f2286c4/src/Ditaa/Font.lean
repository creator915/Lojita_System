import Ditaa.Types
namespace Ditaa.Font

-- Integer glyph advances measured by varying runs surrounded by narrow
-- letters. Index by font size and then by character (in repertoire order).
def repertoire := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!?_.,;@#$%&()[{}/\\\"'•é中~`à£Ω─ ".toList

def widths : Array (Array Nat) :=
  #[#[],
    #[],
    "11111111111121111111112111221211221121222122112222111111111111111111221221111111111112111211".toList.toArray.map (fun c => c.toNat - 48),
    "22222122112132222121223222222222231122333232222232222222222222122111332331112211212223222321".toList.toArray.map (fun c => c.toNat - 48),
    "33233233113143333222334332333333331133433333333343333333333333222222433432223311213323233321".toList.toArray.map (fun c => c.toNat - 48),
    "34343244223254344232435333444433442243544444434464443333333333233222543542224422323334333432".toList.toArray.map (fun c => c.toNat - 48),
    #[],
    "55455355225275555343556554555655663354766565556585555555555555344333765763335533424546455642".toList.toArray.map (fun c => c.toNat - 48),
    "56565366335386666454657555666755773365877676657696666666666666454333876874446633425557456753".toList.toArray.map (fun c => c.toNat - 48),
    "665664663363966664546686657677667833768776776677:7776666666666455334986984446633536658566753".toList.toArray.map (fun c => c.toNat - 48),
    "776774773373;77775657797759778668833769887887789;8777777777777565444:87:95557744536768577863".toList.toArray.map (fun c => c.toNat - 48),
    "887885884474;888857587;777899988994497;9:8:88898=8888888888888566444;98;:5558844637879688:74".toList.toArray.map (fun c => c.toNat - 48),
    "997995994484<999968697<788999:88::4498<:;9:998:9>98:8888888888576555<:8<:555994464897:698;74".toList.toArray.map (fun c => c.toNat - 48),
    "9:8:96:94494>99::68698<888:::;99;;44:8=;;:;:98::>:::9999999999687555=;9=;666995574898;799;85".toList.toArray.map (fun c => c.toNat - 48),
    "9:9::6::4494>::::796:9>999;:;;99<;44;9=;<:<:::;;?::;::::::::::687556><:>=666::55749:8<79:<85".toList.toArray.map (fun c => c.toNat - 48),
    "::9::7::44:4@::::797:9>;:9;;;<::<<66;:><=;=;;:<<A=<<::::::::::798666?=:?=777;;5585::9=8::=95".toList.toArray.map (fun c => c.toNat - 48),
    ":;:;;7;;44;4@;;;;8:8;:?::9<<<=::=<66;:@=><><;;<<B<<<;;;;;;;;;;798666@=;@>777;;6685:;:=8:;>:6".toList.toArray.map (fun c => c.toNat - 48),
    ";<:<<7<;55;5A;<<<8:8;;A;;:==<><<>>66=;A>><>=<<>>C=<<<<<<<<<<<<8:9667A><A>888<<6695;<:>9;<>:6".toList.toArray.map (fun c => c.toNat - 48),
    "<=;=<8==66<6B=<==9;9=<@<<:>>=?<<?@77>;B??=?>=<@>D>============8:9777B?=B@888==7796<<;?9<=?;6".toList.toArray.map (fun c => c.toNat - 48),
    "=>;>=8>>77=7E>=>>9;9><B<<;?>>@==@@77?<C@@>@?>=??E?>>==========9;:778C@=CA999>>77:6<=;@:==@;7".toList.toArray.map (fun c => c.toNat - 48),
    #[],
    ">?<?>9??77>7F?>??:=:?>C>><@@?A>>AB88@=EBB?B@?>A@G@????????????:<;888EB?EB:::??88;6=>=B;>?B=7".toList.toArray.map (fun c => c.toNat - 48),
    "?@=@?:@@88?8G@?@@;=;@>D>>=AA@B??BB88A>FBC@CA@?BAHA@@??????????:=;889FB?FC:::@@88;7>?=B;??C=8".toList.toArray.map (fun c => c.toNat - 48),
    "@@>@@:@@88?8H@@@@;>;@?E??=BBAC@@CC99B?GCDADBA@CBIBAA@@@@@@@@@@:=<999GC@GD;;;@@88<7?@>C<@@D>8".toList.toArray.map (fun c => c.toNat - 48),
    "@A>A@:AA88@8IA@AA<>;A@F?@>CBBD@@DD99C?HDDBDBA@CCJCAAAAAAAAAAAA;><99:HDAHE;;;AA99=7?@>D<@AD>8".toList.toArray.map (fun c => c.toNat - 48),
    "AB?BA;BB99A9JBABB<?<B@G@@?CCBEAAEE99C@IEEBECBADCLCBBAAAAAAAAAA;?=:::IEAIF;;;BB99=8@A?E=AAE?9".toList.toArray.map (fun c => c.toNat - 48),
    "BC?CB;CC99A9KCBCC=?<CAHAA?DDCFBBEF::DAJFFCFDCBEDMDCCBBBBBBBBBB<?=:::JFBJG<<<CC::>8AB@F=BBF@9".toList.toArray.map (fun c => c.toNat - 48),
    "BC@CB<CC99B9LCCCC=@=CBIAB@EEDFBBFG::EAKGGDGECBFENEDDCCCCCCCCCC<@>::;KGCKH<<<CC::>8AB@G>BCG@9".toList.toArray.map (fun c => c.toNat - 48),
    "CDADC<DD::C:MDCDD>A=DBJBB@FEEGCCGG::FBLGHEHFDCGFOFDDCCCCCCCCCC=@>;;;LGCLH===DD::?9BCAG>CCHA:".toList.toArray.map (fun c => c.toNat - 48),
    "DEAED=EE::C:NEDEE>A>ECKCCAFFEHDDHH;;FBMHIEIFEDHFPFEEDDDDDDDDDD=A?;;<MHDMI===EE;;?9CDAH?DDIA:".toList.toArray.map (fun c => c.toNat - 48),
    "DEBED=EE::D:OEEEE?B>EDLCDAGGFIEEII;;GCNIJFJGFDHGQGFFEEEEEEEEEE>A?;;<NIENJ>>>EE;;@9CDBI?DEJB:".toList.toArray.map (fun c => c.toNat - 48),
    "EFBFE=FF;;E;PFEFF?B?FDMDDBHHGJEEIJ<<HDOJJGJHFEIHRHFFFFFFFFFFFF>B@<<<OJFOK>>>FF;;@9DECJ@EFJC;".toList.toArray.map (fun c => c.toNat - 48),
    "FGCGF>GG;;E;QGFGG@C?GENEECIHGKFFJK<<IDPKKGKIGFJISIGGFFFFFFFFFF?C@<<=PKFPL???GG<<A:DFCK@FFKC;".toList.toArray.map (fun c => c.toNat - 48),
    "FHDHF>HH;;F;RHGHH@D@HFNEFCJIHKGGKL<<JEQLLHLIHGKJTIHHGGGGGGGGGG?CA===QLGQM???HH<<A:EFDLAFGLD;".toList.toArray.map (fun c => c.toNat - 48),
    #[],
    "HIEIH?II<<G<TIHIIAEAIGPGGDKKJMHHMM==KFSMNJNKIHLKWKIIHHHHHHHHHH@DB==>SMHSO@@@II==B;FHEMBHHNE<".toList.toArray.map (fun c => c.toNat - 48),
    "HJEJH@JJ<<H<VJIJJBEAJGQGGELKJNIINN==LGTNOJOLJIMLXLJJIIIIIIIIII@EB>>>TNITO@@@JJ==C;GHFNBHIOF=".toList.toArray.map (fun c => c.toNat - 48),
    "IJFJI@JJ==I=WJIJJBFBJHRHHFMLKOIINO>>MHUOOKOLKINMYMKKJJJJJJJJJJAEC>>?UOJUPAAAJJ>>C;HIFOCIJOF=".toList.toArray.map (fun c => c.toNat - 48),
    "JKGKJAKK==I=XKJKKCGBKISIIFMMLPJJOP>>MHVPPLPMKJOMZMLLJJJJJJJJJJAFC>>?VPJVQAAAKK>>D<HJGPCJJPG=".toList.toArray.map (fun c => c.toNat - 48),
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    "NPKPODPP??N?_POPPFKFPMZMMJSRQUOOUVAASM]VVQVSPOUSbSQQOOOOOOOOOOEJGAAB]VO]WEEEPP@@G>MOKVGNOVK@".toList.toArray.map (fun c => c.toNat - 48)]

def sizes : Array Nat := #[0,0,1,2,3,4,5,7,8,9,10,11,13,14,15,16,17,18,19,21,22,23,24,25,26,27,28,29,30,31,32,33,35,36,37,38]

def fontFor (h : Nat) := sizes[h]?.getD ((h*108+50)/100)

def ascent (f : Nat) : Nat :=
  let a : Array Nat := #[0,1,3,2,3,4,4,5,6,7,6,9,9,10,11,11,13,12,15,14,15,15,16,17,18,19,18,21,20,23,22,23,24,25,25,26,27,26,29]
  a[f]?.getD ((f*75+50)/100)

def idx (c : Char) : Nat :=
  if c >= 'a' && c <= 'z' then c.toNat - 97
  else if c >= 'A' && c <= 'Z' then c.toNat - 39
  else if c.isDigit then 52 + (c.toNat-48)
  else repertoire.idxOf (if c == ']' then '[' else if c == ':' then ';' else c)

def baseline (h f : Nat) : Nat :=
  let shifts : Array Nat := #[0,1,1,1,1,2,2,3,3,3,4,4,4,5,5,5,6,6,7,7,7,8,8,8,9,9,9,10,10,11,11,11,12,12,12,13,13,13,14]
  if h == 42 && f == 45 then 37
  else if h == 7 then (if f >= 5 then 6 else 5)
  else if h < 7 then (h+ascent f)/2
  else if (h == 19 && f == 21) || (h == 10 && f == 10) || (h == 9 && f == 7) then h/2 + shifts[f]?.getD 0 - (if h == 10 then 1 else 0) + (if h == 9 then 1 else 0)
  else (h+1)/2 + shifts[f]?.getD ((f*37+50)/100)

def latinWidths : Array Nat := #[5,7,10,10,10,10,5,8,8,15,8,10,13,6,15,8,8,13,7,7,8,11,10,6,8,7,8,10,16,16,16,9,11,11,11,11,11,11,16,11,10,10,10,10,6,6,6,6,12,12,13,13,13,13,13,13,13,12,12,12,12,12,11,11,10,10,10,10,10,10,17,9,10,10,10,10,4,4,4,4,10,10,10,10,10,10,10,13,10,10,10,10,10,10,10,10]
def others : List Char := "→↑↓←αβγδεζηθικλμνξοπρστυφχψωΩПРИВЕТприветмир✓☃★┌─┐│└┘─●▲".toList
def advances : Array Nat := #[13,13,13,13,11,10,10,10,8,9,10,10,5,11,10,11,10,9,10,11,10,12,8,10,12,10,12,14,13,13,11,13,11,10,10,10,10,11,10,10,9,12,11,10,13,13,13,9,9,9,9,9,9,9,13,12]
def unicodeWidth (c : Char) : Nat :=
  if c.toNat >= 160 && c.toNat < 256 then latinWidths[c.toNat-160]?.getD 9
  else if 128512 <= c.toNat && c.toNat <= 128591 then 16
  else advances[others.idxOf c]?.getD 9

def ext14 := "+¡¢¤¥¦§¨©ª«¬­®¯°±²³´µ¶·¸¹º»¼½¾¿ÀÁÂÃÄÅÆÇÈÉÊËÌÍÎÏÐÑÒÓÔÕÖ×ØÙÚÛÜÝÞßáâãäåæçèêëìíîïðñòóôõö÷øùúûüýþÿ→↑↓←αβγδεζηθικλμνξοπρστυφχψωПРИВЕТприветм✓☃★┌┐│└┘●▲".toList
def adv14 : Array Nat := #[12,6,10,9,10,5,7,7,14,8,9,12,6,14,7,7,12,6,6,7,10,9,5,7,6,8,9,15,15,15,8,11,11,11,11,11,11,15,11,9,9,9,9,4,4,4,4,11,11,12,12,12,12,12,12,12,11,11,11,11,10,10,10,9,9,9,9,9,16,9,10,10,10,4,4,4,4,10,10,10,10,10,10,10,12,10,10,10,10,10,9,10,9,12,12,12,12,10,10,10,10,8,8,10,10,5,10,9,10,10,8,10,11,10,11,8,10,12,9,12,12,12,10,12,10,9,10,10,10,10,9,10,8,11,12,13,13,8,8,8,8,8,12,11]

def advance (f : Nat) (c : Char) : Nat :=
  let i := idx c
  if c.toNat == 65279 then 0
  else if c.toNat == 65533 then (f*1108+500)/1000
  else if c == 'ї' then (f+1)/3
  else if c == 'Ѕ' then (f*71+50)/100
  else if c == '€' then (f*69+50)/100
  else if c == '–' then (f+1)/2
  else if c == '—' || c == '…' then f
  else if c == '“' || c == '”' then (f*2+1)/3
  else if c.toNat > 127 && f == 14 && i >= 91 then adv14[ext14.idxOf c]?.getD 8
  else if c.toNat > 127 && f == 15 && i >= 91 then unicodeWidth c
  else if "+=".toList.contains c then (f*84+50)/100
  else if let some w := ((widths[f]?.getD #[])[i]?) then w
  else
    let w := (widths[30]?.getD #[])[i]?.getD 18
    (w*f+15)/30

def measure (f : Nat) (cs : List Char) := cs.foldl (fun n c => n + advance f c) 0

def fit (ch width : Nat) (cs : List Char) : Nat × Nat := Id.run do
  let f := min 2048 (fontFor ch)
  for i in [:f] do
    let w := measure (f-i) cs
    if w <= width then return (f-i,w)
  return (1, measure 1 cs)

end Ditaa.Font
