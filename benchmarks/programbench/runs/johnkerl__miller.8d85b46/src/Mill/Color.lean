import Mill.Types
namespace Mill.Color
open Mill.Types

def colors := "aqua:14,aquamarine1:122,aquamarine3:79,black:0,blue:12,blue1:21,blue3:19,blueviolet:57,cadetblue:72,chartreuse1:118,chartreuse2:112,chartreuse3:70,chartreuse4:64,cornflowerblue:69,cornsilk1:230,cyan1:51,cyan2:50,cyan3:43,darkblue:18,darkcyan:36,darkgoldenrod:136,darkgreen:22,darkkhaki:143,darkmagenta:90,darkolivegreen1:191,darkolivegreen2:155,darkolivegreen3:107,darkorange:208,darkorange3:130,darkred:52,darkseagreen:108,darkseagreen1:158,darkseagreen2:151,darkseagreen3:115,darkseagreen4:65,darkslategray1:123,darkslategray2:87,darkslategray3:116,darkturquoise:44,darkviolet:128,deeppink1:198,deeppink2:197,deeppink3:161,deeppink4:125,deepskyblue1:39,deepskyblue2:38,deepskyblue3:31,deepskyblue4:23,dodgerblue1:33,dodgerblue2:27,dodgerblue3:26,fuchsia:13,gold1:220,gold3:142,green:2,green1:46,green3:34,green4:28,greenyellow:154,grey:8,grey0:16,grey100:231,grey11:234,grey15:235,grey19:236,grey23:237,grey27:238,grey3:232,grey30:239,grey35:240,grey37:59,grey39:241,grey42:242,grey46:243,grey50:244,grey53:102,grey54:245,grey58:246,grey62:247,grey63:139,grey66:248,grey69:145,grey7:233,grey70:249,grey74:250,grey78:251,grey82:252,grey84:188,grey85:253,grey89:254,grey93:255,honeydew2:194,hotpink:205,hotpink2:169,hotpink3:132,indianred:131,indianred1:203,khaki1:228,khaki3:185,lightcoral:210,lightcyan1:195,lightcyan3:152,lightgoldenrod1:227,lightgoldenrod2:186,lightgoldenrod3:179,lightgreen:119,lightpink1:217,lightpink3:174,lightpink4:95,lightsalmon1:216,lightsalmon3:137,lightseagreen:37,lightskyblue1:153,lightskyblue3:109,lightslateblue:105,lightslategrey:103,lightsteelblue:147,lightsteelblue1:189,lightsteelblue3:146,lightyellow3:187,lime:10,magenta1:201,magenta2:165,magenta3:127,maroon:1,mediumorchid:134,mediumorchid1:171,mediumorchid3:133,mediumpurple:104,mediumpurple1:141,mediumpurple2:135,mediumpurple3:97,mediumpurple4:60,mediumspringgreen:49,mediumturquoise:80,mediumvioletred:126,mistyrose1:224,mistyrose3:181,navajowhite1:223,navajowhite3:144,navy:4,navyblue:17,olive:3,orange1:214,orange3:172,orange4:58,orangered1:202,orchid:170,orchid1:213,orchid2:212,palegreen1:121,palegreen3:114,paleturquoise1:159,paleturquoise4:66,palevioletred1:211,pink1:218,pink3:175,plum1:219,plum2:183,plum3:176,plum4:96,purple:129,purple3:56,purple4:54,red:9,red1:196,red3:124,rosybrown:138,royalblue1:63,salmon1:209,sandybrown:215,seagreen1:84,seagreen2:83,seagreen3:78,silver:7,skyblue1:117,skyblue2:111,skyblue3:74,slateblue1:99,slateblue3:61,springgreen1:48,springgreen2:42,springgreen3:35,springgreen4:29,steelblue:67,steelblue1:75,steelblue3:68,tan:180,teal:6,thistle1:225,thistle3:182,turquoise2:45,turquoise4:30,violet:177,wheat1:229,wheat4:101,white:15,yellow:11,yellow1:226,yellow2:190,yellow3:148,yellow4:100"

def table : Opts := (csvList colors).map fun pair =>
  let parts := pair.splitOn ":"
  (parts.headD "",parts.getLast?.getD "")
def ansi (i : Nat) := "\x1b[" ++ (if i < 16 then
    (if i < 8 then "0;" else "1;") ++ toString (30 + i % 8)
  else "1;38;5;" ++ toString i) ++ "m"
def style (name : String) : Option String :=
  match name with
  | "bold" => some "\x1b[1m"
  | "underline" => some "\x1b[4m"
  | "reverse" => some "\x1b[7m"
  | _ => do
    let i ← ((table.lookup name).getD name).toNat?
    if i <= 255 then some (ansi i) else none
def enabled (c : Cmd) :=
  c.opts.foldl (fun b (k,_) => if k == "--no-color" then false else if k == "--always-color" then true else b) false
def paint (c : Cmd) (key : Bool) (s : String) :=
  if !enabled c then s else
    let name := c.opt (if key then "--key-color" else "--value-color")
    let code := if name.isEmpty then (if key then "\x1b[1m\x1b[4m" else "") else (style name).getD ""
    code ++ s ++ "\x1b[0m"
def names := "Available color names:\n\x1b[1mbold\x1b[0m\n\x1b[4munderline\x1b[0m\n\x1b[7mreverse\x1b[0m\n" ++
  String.join (table.map fun (k,v) => ansi (v.toNat?.getD 0) ++ k ++ rep (20-k.length) ' ' ++ "\x1b[0m " ++ v ++ "\n")
def codes := "Available color codes:\n" ++ String.join ((List.range 256).map fun i =>
  let v := toString i
  ansi i ++ rep (3-v.length) ' ' ++ v ++ "\x1b[0m" ++ if i%16 == 15 then "\n" else " ")

end Mill.Color
