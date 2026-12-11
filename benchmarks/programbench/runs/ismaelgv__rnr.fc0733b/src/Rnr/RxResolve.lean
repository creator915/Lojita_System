import Rnr.RxUnicode
import Rnr.RxExtra
namespace Rnr.RxResolve

open Rnr.RxUnicode

-- Keep recognition of a registered property separate from recognition of
-- its values. The CLI distinguishes these two diagnostics.
private def namedProperty (name : String) : Bool :=
  "|age|gcb|graphemeclusterbreak|wb|wordbreak|sb|sentencebreak|ccc|canonicalcombiningclass|blk|block|bc|bidiclass|bmg|bidimirroringglyph|bpt|bidipairedbrackettype|bpb|bidipairedbracket|ce|compositionexclusion|cf|casefolding|cwcf|changeswhencasefolded|cwcm|changeswhencasemapped|cwkcf|changeswhennfkccasefolded|dt|decompositiontype|dm|decompositionmapping|ea|eastasianwidth|fcnfkc|fcnfkcclosure|gc|generalcategory|hst|hangulsyllabletype|incb|indicconjunctbreak|inpc|indicpositionalcategory|insc|indicsyllabiccategory|jg|joininggroup|jt|joiningtype|lb|linebreak|lc|lowercasemapping|na|name|na1|unicode1name|namealias|nfcqc|nfcquickcheck|nfdqc|nfdquickcheck|nfkcqc|nfkcquickcheck|nfkdqc|nfkdquickcheck|nfkccf|nfkccasefold|nt|numerictype|nv|numericvalue|patsyn|patternsyntax|sc|script|scf|simplecasefolding|scx|scriptextensions|slc|simplelowercasemapping|stc|simpletitlecasemapping|suc|simpleuppercasemapping|tc|titlecasemapping|uc|uppercasemapping|vo|verticalorientation|equideo|equivalentunifiedideograph|grbase|graphemebase|grlink|graphemelink|pcm|prependedconcatenationmark|".contains ("|" ++ name ++ "|")

def property (s : String) : Except String (Ranges × Bool) :=
  let parts := ((s.replace "!=" "=").replace ":" "=").splitOn "="
  let explicitKey := parts.length > 1
  let (rawK,rawV) := match parts with
    | [] => ("","")
    | [value] => ("",value)
    | prop :: vs => (prop, "=".intercalate vs)
  let k := stdKey rawK
  let v := stdKey rawV
  let noValue := "Unicode property value not found"
  let noKey := "Unicode property not found"
  if explicitKey && k.isEmpty then .error noKey else
  match Rnr.RxExtra.find? (loose rawK) (loose rawV) with
  | some encoded => .ok (ranges encoded, s.contains "!=")
  | none =>
    let unavailable := ["unknown", "zzzz", "katakanaorhiragana", "hrkt", "surrogate", "cs"].contains v
    .error (if (k.isEmpty && unavailable) || (!k.isEmpty && (namedProperty k || Rnr.RxExtra.binaryKey k)) then noValue else noKey)

end Rnr.RxResolve
