import Mill.Types
import Mill.More
namespace Mill.Dates
open Mill.Types
def invalid := V.atom "error" "(error)"
def pad (n : Nat) := pad0 (toString n) 2

def duration (v : V) (d f : Bool) : String := Id.run do
  let n := v.f.abs.toUInt64.toNat
  let sign := if v.f < 0 then "-" else ""
  let frac := if f then (fixed v.f.abs 6).takeEnd 7 |>.toString else ""
  if !d then return sign ++ pad (n/3600) ++ ":" ++ pad (n/60%60) ++ ":" ++ pad (n%60) ++ frac
  let mut t := ""
  for (amount,unit) in [(n/86400,"d"),(n/3600%24,"h"),(n/60%60,"m"),(n%60,"s")] do
    if amount > 0 || t != "" || unit == "s" then
      t := t ++ (if t == "" then toString amount else pad amount) ++ (if unit == "s" then frac else "") ++ unit
  return sign ++ t

def parseDuration (s : String) (d f : Bool) : V := Id.run do
  let sign : Float := if s.startsWith "-" then -1 else 1
  let mut val : Float := 0
  let mut num := ""
  for c in ((noSign s) ++ (if d then "" else ":")).toList do
    if c.isDigit || c == '.' then num := num.push c
    else
      let some n := readFloat num | return invalid
      num := ""
      val := if !d then 60*val + n else val + n*(if c == 'd' then 86400 else if c == 'h' then 3600 else if c == 'm' then 60 else 1)
  return if f then floatV (val*sign) else intV (val*sign).toInt64.toInt

def days (year month day : Nat) : Int :=
  let y : Int := Int.ofNat year - if month <= 2 then 1 else 0
  let m : Int := Int.ofNat month + if month <= 2 then 9 else -3
  365*y + y/4 - y/100 + y/400 + (153*m+2)/5 + day - 719469

def months := ["January","February","March","April","May","June","July","August","September","October","November","December"]
def weekdays := ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"]
def stamp (nano : Int) (fmt : String) : String := Id.run do
  let t := Mill.More.timestamp nano 9 false
  let iso := (t.take 10).toString
  let y := (t.take 4).toString
  let m := ((t.drop 5).take 2).toString
  let d := ((t.drop 8).take 2).toString
  let h := ((t.drop 11).take 2).toString
  let mi := ((t.drop 14).take 2).toString
  let sec := ((t.drop 17).take 2).toString
  let frac := ((t.drop 20).take 9).toString
  let month := months[(m.toNat?.getD 1)-1]?.getD ""
  let wd := ((nano/86400000000000+4)%7).toNat
  let weekday := weekdays[wd]?.getD ""
  let mut s := fmt
  for i in [1:10] do
    s := s.replace ("%" ++ toString i ++ "S") (sec ++ "." ++ (frac.take i).toString)
  for (k,v) in [("Y",y),("y",(y.takeEnd 2).toString),("m",m),("d",d),("H",h),("M",mi),
                 ("S",sec),("F",iso),("T",h ++ ":" ++ mi ++ ":" ++ sec),("Z","UTC"),("z","+0000"),
                 ("s",toString (nano/1000000000)),("f",(frac.take 6).toString),("N",frac),
                 ("I",pad (((h.toNat?.getD 0)+11)%12 + 1)),("p",if h < "12" then "AM" else "PM"),
                 ("B",month),("b",(month.take 3).toString),("A",weekday),("a",(weekday.take 3).toString),
                 ("w",toString wd),("u",toString (if wd == 0 then 7 else wd)),("%","%")] do
    s := s.replace ("%" ++ k) v
  return s

def parseTime (text fmt : String) (nano : Bool) : V := Id.run do
  let mut cs := text.toList
  let mut spec := false
  let mut fields : Opts := []
  let f := (fmt.replace "%F" "%Y-%m-%d").replace "%T" "%H:%M:%S"
  for ch in f.toList do
    if spec then
      if ch.isDigit then continue
      spec := false
      let n := if ch == 'Y' then 4 else if ch == 'b' || ch == 'a' then 3 else if ch == 'z' then 5 else if ch == 's' then cs.length else 2
      let s := String.ofList (cs.take n)
      if s.length != n then return invalid
      cs := cs.drop n
      fields := (String.singleton ch,s)::fields
      if ch == 'S' && cs.head? == some '.' then
        let frac := (cs.drop 1).takeWhile Char.isDigit
        fields := ("f",String.ofList frac)::fields
        cs := cs.drop (frac.length+1)
    else if ch == '%' then spec := true
    else
      if cs.head? != some ch then return invalid
      cs := cs.drop 1
  let c : Cmd := {opts := fields}
  if c.has "s" then return infer (c.opt "s")
  let y := c.num "Y" (if c.has "y" then (if c.num "y" > 68 then 1900 else 2000) + c.num "y" else 1970)
  let m := c.num "m" (if c.has "b" then months.findIdx (fun name => name.startsWith (c.opt "b")) + 1 else 1)
  let d := c.num "d" 1
  if m < 1 || m > 12 || d < 1 || d > 31 then return invalid
  let n := days y m d * 86400 + Int.ofNat (3600*c.num "H" + 60*c.num "M" + c.num "S")
  let frac := ((c.opt "f" ++ "000000000").take 9).toString.toNat?.getD 0
  if nano then return intV (n*1000000000 + frac)
  return if frac == 0 then intV n else floatV (iFloat n + nf frac/1000000000)

def call (name : String) (a b : V) : V := Id.run do
  if name.endsWith "hms" then return str (duration a (name.endsWith "dhms") (name.startsWith "f"))
  if name.startsWith "hms" || name.startsWith "dhms" then return parseDuration a.s (name.startsWith "d") (name.endsWith "fsec")
  if name.startsWith "strp" || name.endsWith "sec" then
    let fmt := if name.startsWith "strp" then b.s else if name.startsWith "gmt" then "%FT%T" else "%F %T"
    return parseTime a.s fmt (name.contains "nsec" || name.startsWith "strpn")
  if !a.numeric then return if a.blank && (b.blank || name.startsWith "strf") then a else invalid
  let nano := if name.startsWith "nsec" || name.startsWith "strfn" then a.i else Mill.More.epochNanos a 1
  if name.startsWith "strf" then return str (stamp nano b.s)
  let s := Mill.More.timestamp nano (min 9 b.i.toNat) (name.endsWith "date")
  return str (if name.contains "local" then (s.replace "T" " ").replace "Z" "" else s)

end Mill.Dates
