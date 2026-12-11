import Ag.Types
import Ag.Kinds
import Ag.Yaml
import Ag.RuleSchema
import Ag.RuleRegex
namespace Ag.RuleCheck
open Ag.Types Ag.Yaml Ag.RuleSchema

abbrev Kinds := String → String → String → List Hit
abbrev Find := String → String → String → String → String → List Hit

def jsKinds := ("ERROR arguments array array_pattern arrow_function assignment_expression assignment_pattern augmented_assignment_expression await_expression binary_expression break_statement call_expression catch_clause class class_body class_declaration class_heritage class_static_block comment continue_statement debugger_statement declaration decorator do_statement else_clause empty_statement escape_sequence export_clause export_specifier export_statement expression expression_statement extends_clause false field_definition finally_clause for_in_statement for_statement formal_parameters function_declaration function_expression generator_function generator_function_declaration hash_bang_line identifier if_statement import import_attribute import_clause import_specifier import_statement jsx_attribute jsx_closing_element jsx_element jsx_expression jsx_namespace_name jsx_opening_element jsx_self_closing_element jsx_text labeled_statement lexical_declaration member_expression meta_property method_definition named_imports namespace_export namespace_import new_expression null number object object_assignment_pattern object_pattern optional_chain pair pair_pattern parenthesized_expression pattern private_property_identifier program property_identifier regex regex_flags regex_pattern rest_pattern return_statement sequence_expression shorthand_property_identifier shorthand_property_identifier_pattern spread_element statement statement_block statement_identifier string string_fragment subscript_expression super switch_body switch_case switch_default switch_statement template_string template_substitution ternary_expression this throw_statement true try_statement unary_expression undefined update_expression variable_declaration variable_declarator while_statement with_statement yield_expression using_declaration computed_property_name primary_expression html_character_reference namespace_identifier").splitOn " "

def tsKinds := ("abstract_class_declaration abstract_method_signature accessibility_modifier adding_type_annotation ambient_declaration array_type as_expression asserts_annotation call_signature conditional_type construct_signature constructor_type constraint default_type enum_assignment enum_body enum_declaration existensial_type extends_type_clause flow_maybe_type function_signature function_type generic_type implements_clause import_alias index_signature index_type_query infer_type instantiation_expression interface_body interface_declaration internal_module intersection_type keyof_type literal_type lookup_type mapped_type_clause method_signature module namespace_identifier nested_identifier nested_type_identifier non_null_expression object_type omitting_type_annotation optional_parameter optional_type opting_type_annotation parenthesized_type predefined_type property_signature public_field_definition readonly_type required_parameter rest_type satisfies_expression template_literal_type template_type this_type tuple_type type type_alias_declaration type_annotation type_arguments type_assertion type_identifier type_parameter type_parameters type_predicate type_predicate_annotation type_query union_type unique_type").splitOn " "

def pyKinds := ("ERROR aliased_import argument_list as_pattern as_pattern_target assert_statement assignment attribute augmented_assignment await binary_operator block boolean_operator break_statement call case_clause case_pattern chevron class_definition class_pattern comment comparison_operator complex_pattern concatenated_string conditional_expression constrained_type continue_statement decorator decorated_definition default_parameter delete_statement dict_pattern dictionary dictionary_comprehension dictionary_splat dictionary_splat_pattern dotted_name elif_clause ellipsis else_clause escape_interpolation escape_sequence except_clause except_group_clause exec_statement expression expression_list expression_statement false finally_clause float for_in_clause for_statement format_expression format_specifier function_definition future_import_statement generator_expression generic_type global_statement identifier if_clause if_statement import_from_statement import_prefix import_statement integer interpolation keyword_argument keyword_pattern keyword_separator lambda lambda_parameters line_continuation list list_comprehension list_pattern list_splat list_splat_pattern match_statement member_type module named_expression none nonlocal_statement not_operator pair parameter parameters parenthesized_expression parenthesized_list_splat pass_statement pattern pattern_list positional_separator primary_expression print_statement raise_statement relative_import return_statement set set_comprehension slice splat_pattern splat_type string string_content string_end string_start subscript true try_statement tuple tuple_pattern type type_alias_statement type_conversion type_parameter typed_default_parameter typed_parameter unary_operator union_pattern union_type while_statement wildcard_import with_clause with_item with_statement yield yield_from").splitOn " "

def validKind (lang k : String) : Bool :=
  if k == "ERROR" then true
  else if lang == "JavaScript" || lang == "Jsx" then jsKinds.contains k
  else if ["TypeScript","Tsx","TSX"].contains lang then jsKinds.contains k || tsKinds.contains k
  else if lang == "Python" then pyKinds.contains k
  else if let some ns := Ag.Kinds.nodes lang then ns.contains k
  else !(["foo","bar","foobar","xyz","abc","rubbish","wrong","invalid","unknown","nope","unknownkind"].contains k ||
    ["not_a","fake","bogus","nonsense","invalid","does_not","no_such","nosuch","missing_kind","notareal","notareal","nonexistent","non_existing","unknown"].any (fun p : String => k.toLower.contains p))

def varChar (c : Char) := c.isUpper || c == '_' || c.isDigit
def varStart (c : Char) := c.isUpper || c == '_'
def varName (s : String) := (s.dropWhile (· == '$')).toString

def isMeta (s : String) :=
  let name := varName s
  let count := s.length - name.length
  count ≥ 1 && count ≤ 3 && (name.toList.head?.any varStart && name.toList.all varChar || count == 3 && name.isEmpty)

private def varScan (fixer : Bool) : Nat → List Char → List String
  | 0,_ | _, [] => []
  | n+1, '$'::cs =>
    let xs := cs.dropWhile (· == '$')
    let (nm,rest) := xs.span varChar
    if nm.head?.any (fun c => varStart c || fixer && c.isDigit) then String.ofList nm :: varScan fixer n rest else varScan fixer n xs
  | n+1,_::cs => varScan fixer n cs

def varsIn (s : String) := varScan false (s.length+1) s.toList

def knownVars : Nat → Val → List String
  | 0,_ => []
  | n+1,v => ((v.pairs.flatMap fun (k,t) =>
      (if k == "pattern" then varsIn (patSrc t) else []) ++ knownVars n t)
      ++ v.items.flatMap (knownVars n)).filter (fun x => !x.startsWith "_")

def badKind (k : String) := chain ["Invalid Kind","Kind " ++ tick k ++ " is invalid."]

private def selectorError (lang s : String) : Option String := Id.run do
  let tokens := (((((s.replace ">" " ").replace "+" " ").replace "~" " ").replace "," " ").splitOn " ").filter (· != "")
  if let some c := s.toList.find? (fun c => c != '_' && !c.isAlphanum && !c.isWhitespace && !".:+~>,-()".toList.contains c) then
    return some ("Illegal character " ++ String.singleton c ++ " encountered")
  if s.startsWith "(" then return some "Missing Selector"
  if s.contains '.' then return some "class-selector is not supported yet"
  for t in tokens do
    let k := String.ofList (t.toList.takeWhile (fun c => c.isAlphanum || c == '_' || c == '-'))
    if let some c := k.toList.head? then
      if c.isDigit then return some ("Illegal character " ++ String.singleton c ++ " encountered")
      if !validKind lang k then return some (badKind k)
  return none

private def fieldOK (lang f : String) :=
  let common := "name body value key argument arguments function object property index condition consequence alternative left right operator label parameters parameter declaration declarator initializer type return_type type_parameters type_arguments field children alias module module_name source path pattern element result iterable superclass constructor update increment type_annotation expression function_declarator parameter_list format_specifier conversion import decorators optional_chain kind attributes constraint scope namespace start end object_type index_type"
  (Ag.Kinds.fields lang).any (·.contains f) || (common.splitOn " ").contains f || (!["JavaScript","TypeScript","Tsx","Python"].contains lang && validKind lang f)

private def statSep (s : String) : Bool := Id.run do
  let mut depth := 0
  let mut quote := none
  let mut escaped := false
  let mut previous := false
  for c in s.toList do
    if let some q := quote then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == q then quote := none
    else
      if previous && !c.isWhitespace && c != ';' then return true
      if c == '\'' || c == '"' || c == '\x60' then quote := some c
      else if "({[".toList.contains c then depth := depth+1
      else if ")}]".toList.contains c then depth := depth-1
      else if c == ';' && depth == 0 then previous := true
  return false

private def definitelyIncomplete (s : String) :=
  ["(","{","[","&&","=","???","=>"].any (fun p : String => s.endsWith p)

private def errorPrefix (k : String) := tick k ++ " is not configured correctly."
private def patternErr (s : String) := chain ["Rule contains invalid pattern matcher.",s]
private def refsErr (s : String) := chain ["Rule contains invalid matches reference.",s]

def verifyExpr (lang : String) (utils : Val) (kinds : Kinds) :
    Nat → Val → List String → Except String Bool
  | 0,_,_ => .error "rule nesting limit exceeded"
  | n+1,v,visited => do
    let v := asRule v
    if v.pairs.isEmpty then throw "Rule must have one positive matcher."
    let mut bounded := false
    if let some p := v.get? "pattern" then
      let ctxt := patSrc p
      let sel := patSel p
      let s := trim ctxt
      if s.isEmpty then throw (patternErr ("No AST root is detected. Please check the pattern source " ++ tick ctxt ++ "."))
      if !sel.isEmpty then
        if !validKind lang sel then throw (patternErr ("Kind " ++ tick sel ++ " is invalid."))
        if ["identifier","number","call_expression","member_expression","string","object","array"].contains sel &&
            (kinds lang sel ctxt).isEmpty && !ctxt.contains '$' then
          throw (patternErr ("Fails to create Contextual pattern: selector " ++ tick sel ++ " matches no node in the context " ++ tick ctxt ++ "."))
      if sel.isEmpty && statSep s then
        throw (patternErr ("Multiple AST nodes are detected. Please check the pattern source " ++ tick ctxt ++ "."))
      bounded := !sel.isEmpty || (!isMeta s && !definitelyIncomplete s)
    if let some p := v.get? "kind" then
      if let some e := selectorError lang p.scalar then throw (chain ["Rule contains invalid kind matcher.",e])
      bounded := true
    if let some p := v.get? "regex" then
      if let .error e := Ag.RuleRegex.compile p.scalar then throw (chain ["Rule contains invalid regex matcher.","Parsing text matcher fails.",e])
    if let some p := v.get? "nthChild" then
      let pos := (nthPos p).scalar
      if let some c := pos.toList.find? (fun c => !(c.isDigit || c.isWhitespace || "n-+".toList.contains c)) then
        throw (chain ["Rule contains invalid nthChild.","Illegal character " ++ String.singleton c ++ " encountered"])
      if let some ofr := p.get? "ofRule" then let _ ← verifyExpr lang utils kinds n ofr visited
    if let some p := v.get? "range" then
      let (sr,sc) := (position (p.get "start")).getD (0,0)
      let (er,ec) := (position (p.get "end")).getD (0,0)
      if er < sr || sr == er && ec < sc then
        throw (chain ["Rule contains invalid range matcher.","The start position must be before the end position."])
    for k in relations do
      if let some p := v.get? k then
        if let some f := p.get? "field" then
          if k == "precedes" || k == "follows" then throw "field is only supported in has/inside."
          unless fieldOK lang f.scalar do throw ("Relational rule contains invalid field " ++ f.scalar ++ ".")
        if let some stop := optVal p "stopBy" then
          if stop.map? then let _ ← verifyExpr lang utils kinds n stop visited
        let _ ← verifyExpr lang utils kinds n (cutRelations p) visited
    if let some p := v.get? "all" then
      for sub in p.items do
        let someBound ← verifyExpr lang utils kinds n sub visited
        bounded := bounded || someBound
    if let some p := v.get? "any" then
      let mut each := true
      for sub in p.items do
        let someBound ← verifyExpr lang utils kinds n sub visited
        each := each && someBound
      bounded := bounded || each
    if let some p := v.get? "not" then let _ ← verifyExpr lang utils kinds n p visited
    if let some m := v.get? "matches" then
      let id := m.scalar
      if visited.contains id then throw (refsErr ("Rule " ++ tick id ++ " has a cyclic dependency in its \x60matches\x60 sub-rule."))
      let some u := utils.get? id | throw (refsErr ("Rule " ++ tick id ++ " is not defined."))
      let has ← verifyExpr lang utils kinds n u (id::visited)
      bounded := bounded || has
    return bounded

def undef (var k : String) := "Undefined meta var " ++ tick var ++ " used in " ++ tick k ++ "."

structure Trans where
  var : String
  op : String
  args : Val
  deriving Inhabited

private def transParts (s : String) : List String := Id.run do
  let mut quote := none
  let mut escaped := false
  let mut bracket := 0
  let mut buf := ""
  let mut parts := []
  for c in s.toList do
    if let some q := quote then
      buf := buf.push c
      if escaped then escaped := false
      else if c == '\\' && q == '"' then escaped := true
      else if c == q then quote := none
    else if c == '\'' || c == '"' then
      quote := some c
      buf := buf.push c
    else if c == '[' then
      bracket := bracket+1
      buf := buf.push c
    else if c == ']' then
      bracket := bracket-1
      buf := buf.push c
    else if c == ',' && bracket == 0 then
      parts := trim buf :: parts
      buf := ""
    else buf := buf.push c
  return (trim buf :: parts).reverse

private def decodeTrans (var : String) (t : Val) : Except String Trans := do
  if let some s := t.string? then
    let op := trim (String.ofList (s.toList.takeWhile (· != '(')))
    let failMsg := chain ["Cannot parse transform string.",tick s ++ " has syntax error."]
    if !transforms.contains op || !s.endsWith ")" then throw failMsg
    let parts := transParts ((s.drop (op.length+1)).dropEnd 1).toString
    let source := (parts.head?.map trim).getD ""
    let permitted := match op with
      | "convert" => ["toCase","separatedBy"]
      | "substring" => ["startChar","endChar"]
      | "replace" => ["replace","by"]
      | _ => ["rewriters","joinBy"]
    let mut args := [("source", Val.str source)]
    if source.isEmpty then throw failMsg
    for p in parts.drop 1 do
      unless p.contains '=' do throw failMsg
      let name := trim (String.ofList (p.toList.takeWhile (· != '=')))
      if !permitted.contains name then throw (chain ["Cannot parse transform string.",tick name ++ " is not a valid argument."])
      let arg := trim (String.ofList ((p.toList.dropWhile (· != '=')).drop 1))
      let val := ((docs arg).head?.bind Except.toOption).getD (.str arg)
      if ["startChar","endChar"].contains name && (val.string?.isSome || val.scalar.toInt?.isNone) then
        throw (chain ["Cannot parse transform string.","Invalid argument value.",invalid val "i32"])
      if name == "toCase" && !casesAllowed.contains val.scalar then
        throw (chain ["Cannot parse transform string.","Invalid argument value.","unknown variant " ++ tick val.scalar ++ ", expected one of " ++ String.intercalate ", " (casesAllowed.map tick)])
      args := args ++ [(name,val)]
    let ab := Val.obj args
    let required := match op with
      | "convert" => ["toCase"] | "replace" => ["replace","by"] | "rewrite" => ["rewriters"] | _ => []
    if !required.all (fun k => ab.has k) then throw failMsg
    return ⟨var,op,ab⟩
  let some (op,args) := t.pairs.head? | throw (untag "Transformation")
  return ⟨var,op,args⟩

private def ordered (base : List String) (pending : List Trans) : Except String (List Trans) := do
  let mut known := base
  let mut remaining := pending
  let mut answer := []
  for _ in List.range pending.length do
    if let some t := remaining.find? (fun t => known.contains (varName (strField t.args "source")) && (strField t.args "source") != "$"++t.var) then
      if known.contains t.var then throw (chain [errorPrefix "transform","Transform var " ++ tick t.var ++ " has already defined."])
      answer := t :: answer
      known := t.var :: known
      remaining := remaining.filter (fun x => x.var != t.var)
    else break
  if let some t := remaining.head? then
    let s := strField t.args "source"
    if remaining.any (fun tr => tr.var == varName s) then
      throw (chain [errorPrefix "transform",tick (varName s) ++ " has a cyclic dependency."])
    if base.contains t.var then throw (chain [errorPrefix "transform","Transform var " ++ tick t.var ++ " has already defined."])
    throw (undef (varName s) "transform")
  return answer.reverse

structure Rule where
  id : String
  lang : String
  body : Val
  utils : Val
  constraints : List (String × Val)
  transform : List Trans
  fix? : Option String
  fixer : Val := .nil
  severity : String
  message : String
  note : Option String
  metadata : List (String × String)
  metaData? : Option Val := none
  markConfig : Option Val := none
  files : Option (List String)
  ignores : List String
  deriving Inhabited

def basenameId (path : String) :=
  if path == "INLINE_RULES" then ""
  else
    let name := ((path.splitOn "/").getLast?).getD path
    let parts := name.splitOn "."
    if parts.length ≤ 1 then name else String.intercalate "." parts.dropLast

def unboundedMsg := "Rule must specify a set of AST kinds to match. Try adding \x60kind\x60 rule."

def checked (v : Val) (lang path : String) (kinds : Kinds) (inherited : List String := []) : Except String (Rule × Bool) := do
  let body := asRule (v.get "rule")
  let utils := v.get "utils"
  let cs := (v.get "constraints").pairs
  for (id,u) in utils.pairs do
    let _ ← (verifyExpr lang utils kinds 128 u [id]).mapError (fun e => chain [errorPrefix "utils",e])
  let bounded ← (verifyExpr lang utils kinds 128 body []).mapError (fun e => chain [errorPrefix "rule",e])
  for (_,u) in cs do
    let _ ← (verifyExpr lang utils kinds 128 u []).mapError (fun e => chain [errorPrefix "constraints",e])
  let mut names := knownVars 128 body ++ knownVars 128 utils ++ inherited
  for (_,u) in cs do names := names ++ knownVars 128 u
  for (k,_) in cs do unless names.contains k do throw (undef k "constraints")
  let mut ts := []
  for (k,t) in (v.get "transform").pairs do
    let tr ← (decodeTrans k t).mapError (fun e => chain [errorPrefix "transform",e])
    let src := strField tr.args "source"
    if !isMeta src then throw (chain [errorPrefix "transform","source " ++ tick src ++ " should be $-prefixed."])
    ts := ts ++ [tr]
  let sorted ← ordered names ts
  names := names ++ sorted.map Trans.var
  let f := v.get "fix"
  let defs := if f.seq? then f.items else [f]
  for defn in defs do
    for side in ["expandStart","expandEnd"] do
      if let some rel := optVal defn side then
        let _ ← (verifyExpr lang utils kinds 128 (cutRelations rel) []).mapError (fun e =>
          chain ["\x60fix\x60 pattern is invalid.","Fixer expansion contains invalid rule.",e])
  let fix? := (fixText f).orElse (fun _ => f.items.head?.bind fixText)
  for item in f.items do
    unless item.has "title" do throw (chain ["\x60fix\x60 pattern is invalid.","Fixer in list must have title."])
  if let some tpl := fix? then
    for k in varScan true (tpl.length+1) tpl.toList do unless names.contains k do throw (undef k "fix")
  let id := strField v "id"
  let r : Rule := {
    id := if id.isEmpty then basenameId path else id
    lang, body, utils, constraints := cs, transform := sorted, fix?, fixer := defs.headD .nil
    message := strField v "message", note := (optVal v "note").map Val.scalar
    severity := strField v "severity" "hint"
    metadata := (v.get "metadata").pairs.map (fun (k,t) => (k,t.scalar))
    metaData? := optVal v "metadata", markConfig := optVal v "labels"
    files := (optVal v "files").map (fun t => t.items.map Val.scalar)
    ignores := (v.get "ignores").items.map Val.scalar
  }
  return (r,bounded)

end Ag.RuleCheck
