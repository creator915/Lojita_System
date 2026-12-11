import Chrom.Types
import Chrom.Profiles
import Chrom.Markup
import Std.Data.HashMap
namespace Chrom.Family
open Chrom.Types Chrom.Profiles Chrom.Markup

def val (p : Profile) (key d : String) := p.getD key d
def token (k : String) (v : List Char) : Tok := ⟨k, String.ofList v⟩
def wordish (c : Char) := c.isAlphanum || c == '_' || c.toNat ≥ 128
def spaceKey (c : Char) := if c == '\n' then "%new" else if c == '\t' then "%tab" else "%space"

def numeric (p : Profile) (c : Char) (cs : List Char) : Tok × List Char := Id.run do
  if c == '0' then
    if let h::rest := cs then
      let (sk,test) : String × (Char → Bool) :=
        if h.toLower == 'x' then ("%hex", fun x => (hexVal x).isSome || x == '_')
        else if h.toLower == 'b' then ("%bin", fun x => x == '0' || x == '1' || x == '_')
        else if h.toLower == 'o' then ("%oct", fun x => ('0' ≤ x && x ≤ '7') || x == '_')
        else ("", fun _ => false)
      if sk != "" && (rest.head?.map test).getD false then
        let k := val p sk "LiteralNumberInteger"
        return (token k (c::h::rest.takeWhile test), rest.dropWhile test)
  let digs := fun x : Char => x.isDigit || x == '_'
  let mut lexeme := c::cs.takeWhile digs
  let mut tail := cs.dropWhile digs
  let mut cat := if lexeme == ['0'] then "%zero" else "%dec"
  match tail with
  | '.'::d::ds =>
    if d.isDigit then
      cat := "%float"
      lexeme := lexeme ++ '.'::d::ds.takeWhile digs
      tail := ds.dropWhile digs
  | _ => pure ()
  if let e::ds := tail then
    if e.toLower == 'e' then
      let (sign,more) : List Char × List Char := match ds with
        | '+'::t => (['+'],t) | '-'::t => (['-'],t) | _ => ([],ds)
      if (more.head?.map Char.isDigit).getD false then
        lexeme := lexeme ++ [e] ++ sign ++ more.takeWhile digs
        tail := more.dropWhile digs
        cat := "%expo"
  return (token (val p cat "LiteralNumberInteger") lexeme, tail)

def stringParts (p : Profile) (q : Char) (idx : String) (src : List Char) : List Tok × List Char :=
  let k := val p ("body" ++ idx) "LiteralString"
  let e := val p ("end" ++ idx) k
  let esc := val p ("esc" ++ idx) k
  go k e esc src [] [token (val p ("open" ++ idx) k) [q]]
where
  go (k e esc : String) : List Char → List Char → List Tok → List Tok × List Char
    | [], chunk, rev => ((token k chunk.reverse :: rev).reverse, [])
    | '\\'::z::tl, chunk, rev => go k e esc tl [] (token esc ['\\',z] :: token k chunk.reverse :: rev)
    | c::tl, chunk, rev => if c == q then ((token e [c] :: token k chunk.reverse :: rev).reverse, tl)
                           else go k e esc tl (c::chunk) rev

def cmPairs : List (String × String) := [("#",""),("//",""),("--",""),(";",""),("%",""),("!",""),("/*","*/"),("(*","*)"),("<!--","-->")]
def opList := ["...", "+:=", "===", "==", "<=", ">=", "!=", "<>", "&&","||","++","--","+=","-=","*=","/=","%=","->","<-","=>","::",":=","**","//","..","<<",">>"]

def lex (lang src : String) : List Tok := Id.run do
  let p := get lang
  if p.isEmpty then return [⟨"Text",src⟩]
  let cm := (cmPairs.zipIdx.filterMap fun ((a,b),i) =>
    let cmk := val p ("cm" ++ toString i) ""
    let textk := val p ("ct" ++ toString i) ""
    if cmk.startsWith "Comment" && textk.startsWith "Comment" then
      some (a,b,cmk,textk,val p ("cn" ++ toString i) "")
    else none)
  return loop p cm (src.length+1) src.toList "" true []
where
  loop (p : Profile) (cm : List (String × String × String × String × String)) : Nat → List Char → String → Bool → List Tok → List Tok
    | _, [], _, _, rev => rev.reverse
    | 0, rest, _, _, rev => (token "Text" rest::rev).reverse
    | n+1, cs@(c::tl), prev, bol, rev => Id.run do
      if c.isWhitespace then
        let key := spaceKey c
        let same := fun d : Char => d.isWhitespace && val p (spaceKey d) "Text" == val p key "Text"
        let v := c::tl.takeWhile same
        return loop p cm n (tl.dropWhile same) prev (bol || v.contains '\n') (token (val p key "Text") v :: rev)
      if let some (a,b,k,ct,cn) := cm.find? (fun (a,_) => a.toList.isPrefixOf cs) then
        let rest := cs.drop a.length
        let (body,tail) := untilSeq (if b.isEmpty then ['\n'] else b.toList) rest
        let closer := if b.isEmpty then [] else tail.take b.length
        let incl := (if b.isEmpty && !tail.isEmpty && cn.startsWith "Comment" then ['\n'] else [])
        let ts := token ct (body ++ closer ++ incl) :: token k a.toList :: rev
        return loop p cm n (tail.drop (closer.length+incl.length)) "" (!incl.isEmpty) ts
      if c.isDigit then
        let (t,tail) := numeric p c tl
        return loop p cm n tail "" false (t::rev)
      if wordish c then
        let name := String.ofList (c::tl.takeWhile wordish)
        let tail := tl.dropWhile wordish
        let base := val p (if (tail.dropWhile Char.isWhitespace).head? == some '(' then "%call" else if c.isUpper then "%cap" else "%name") "Name"
        let defKind := if lang == "Haskell" && bol && c.isLower then "NameFunction" else base
        let k := val p ("after:" ++ prev) defKind
        let k := val p name k
        let k := if (tail.head?.map Char.isWhitespace).getD false then val p ("kw:" ++ name) k else k
        return loop p cm n tail name false (⟨k,name⟩::rev)
      if let some idx := ['\'','"',Char.ofNat 96].idxOf? c then
        let si := toString idx
        let b := val p ("body" ++ si) ""
        if b.startsWith "Literal" || b.startsWith "Comment" || (val p ("open"++si) "").startsWith "LiteralString" then
          let (ts,rest) := stringParts p c si tl
          return loop p cm n rest "" false (ts.reverse ++ rev)
      let op := (opList.find? (fun x => p.contains ("op"++x) && x.toList.isPrefixOf cs)).getD (String.singleton c)
      let kind := val p ("op"++op) (val p ("%name") "Text")
      return loop p cm n (tl.drop (op.length-1)) "" false (⟨kind,op⟩::rev)

end Chrom.Family
