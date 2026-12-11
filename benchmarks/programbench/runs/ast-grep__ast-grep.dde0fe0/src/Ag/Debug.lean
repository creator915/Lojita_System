import Std
import Ag.Types
import Ag.Parse
import Ag.Syntax
import Ag.Lang
import Ag.Kinds
import Ag.DebugTree
import Ag.DebugExpr
import Ag.DebugStmt
import Ag.DebugData
namespace Ag.Debug
open Ag.DebugTree Ag.DebugExpr Ag.DebugStmt Ag.DebugData

private def parse : Nat → Ctx → Parser
  | 0, c => fun _ gs => node "ERROR" (gs.map (scalar c))
  | f+1, c => fun mode gs =>
    let c := if mode == "bodyList" then { c with inBody := true } else c
    let mode := if mode == "bodyList" then "stmtList" else mode
    let p := parse f c
    match runData c p mode gs with
    | some n => n
    | none => standard c p mode gs

private def rootName (lang : String) : String :=
  match lang with
  | "py" | "haskell" => "module"
  | "rust" | "go" | "swift" | "kotlin" | "scala" => "source_file"
  | "c" | "cpp" => "translation_unit"
  | "cs" => "compilation_unit"
  | "html" | "json" => "document"
  | "css" => "stylesheet"
  | "yaml" => "stream"
  | "lua" => "chunk"
  | _ => "program"

private def isUnexpected (n : N) := n.k.startsWith "UNEXPECTED "
private def expando (lang : String) : Char :=
  if ["c","cpp"].contains lang then '𐀀' else if lang == "html" then 'z' else if lang == "css" then '_'
  else if ["py","go","rust","ruby","cs","kotlin","swift","php"].contains lang then 'µ'
  else '$'

private def cookedText (lang src : String) : String := Id.run do
  let repl := expando lang
  if repl == '$' then return src
  let (rev,count) := src.toList.foldl (fun (st : List Char × Nat) x =>
    if x == '$' then (st.1,st.2+1)
    else
      let replace := x.isUpper || x == '_' || st.2 >= 3
      (x :: List.replicate st.2 (if replace then repl else '$') ++ st.1,0)) ([],0)
  return String.ofList ((List.replicate count (if count >= 3 then repl else '$') ++ rev).reverse)

private def cooked (c : Ctx) := cookedText c.lang c.src

private def nodeMeta (c : Ctx) (n : N) : Option String :=
  let s := cookedText c.lang (n.text c)
  let ch := expando c.lang
  if ch == '$' then metaName s else
    let (ds,rest) := s.toList.span (· == ch)
    if ds.isEmpty then none else metaName (String.ofList (List.replicate ds.length '$' ++ rest))

private def rawDollar (n : N) (c : Ctx) : Bool :=
  ["py","go","cs","kotlin"].contains c.lang && n.named && n.ns.isEmpty && !isQuote (n.text c) &&
    !["string_content","string_start","string_end","comment","string_literal","interpreted_string_literal_content"].contains n.k &&
    (n.text c).startsWith "$" && (c.raw || (cookedText c.lang (n.text c)).startsWith "$")

private def dollarRecover (c : Ctx) : Nat → N → List N
  | 0,n => [n]
  | f+1,n =>
    if rawDollar n c then
      let cnt := ((n.text c).toList.takeWhile (· == '$')).length
      let stop := n.lo + cnt
      let e := node "ERROR" [if c.lang == "kotlin" then N.mk "$" n.lo stop false "" [] else fromRange "UNEXPECTED '$'" n.lo stop]
      [e] ++ (if stop < n.hi then [n.span stop n.hi] else [])
    else if n.ns.isEmpty then [n] else
      let ns := n.ns.flatMap (dollarRecover c f)
      let (errs,rest) := ns.span (fun x => x.k == "ERROR" && (x.ns.any isUnexpected || c.lang == "kotlin" && x.ns.any (·.k == "$")))
      let keep := n.k == rootName c.lang || n.k == "ERROR"
      if n.k == "ERROR" && !errs.isEmpty then [N.mk n.k n.lo n.hi n.named n.field (errs.flatMap N.ns ++ rest)]
      else if keep || errs.isEmpty then [N.mk n.k n.lo n.hi n.named n.field ns]
      else if rest.isEmpty then errs ++ (if c.py && n.k == "block" then [N.mk n.k n.hi n.hi true n.field []] else [])
      else errs ++ [N.mk n.k (rest.headD default).lo n.hi n.named n.field rest]

private def ctx (lang pat : String) (raw := false) : Ctx := ⟨langId lang,pat,raw,false⟩

private def fuel (c : Ctx) := 12 * c.src.length + 48


private def fromSyntax (fuel : Nat) (n : Ag.Syntax.N) (field := "") : N :=
  let children := match fuel with
    | 0 => []
    | m+1 => n.cs.zipIdx.map fun (child,i) =>
      let ck := child.k
      let fld := match n.k with
        | "call" => if ck == "argument_list" then "arguments" else if child.named then (if n.cs.length > 2 && i == 0 then "receiver" else "method") else ""
        | "function_call" => if ck == "arguments" then "arguments" else "name"
        | "function_declaration" | "method" => if ["method_parameters","parameters"].contains ck then "parameters"
          else if ["body_statement","block"].contains ck then "body" else if child.named then "name" else ""
        | "parameters" => if child.named then "name" else ""
        | "chunk" => if child.cs.head?.any (·.v == "local") then "local_declaration" else ""
        | _ => ""
      fromSyntax m child fld
  N.mk n.k n.a.byte n.b.byte n.named field children

private def hasAltGrammar (c : Ctx) : Bool :=
  let s := c.src.trimAsciiStart.toString
  ["lua","ruby"].contains c.lang ||
    c.lang == "php" && s.startsWith "echo " ||
    c.lang == "cs" && s.contains "class " ||
    c.lang == "java" && s.contains "class " ||
    c.lang == "kotlin" && s.startsWith "fun " || c.lang == "swift" && s.startsWith "func "

private def tree (c : Ctx) : N :=
  if hasAltGrammar c && (!c.raw || !c.src.contains "$") then fromSyntax (fuel c) (Ag.Parse.syntaxTree c.lang c.src) else
  let gs := groups c
  let ns := (parse (fuel c) c "stmtList" gs).ns
  let endPos := c.src.utf8ByteSize
  let start := gs.head?.map G.lo |>.getD endPos
  let root := N.mk (rootName c.lang) start endPos true "" ns
  if c.src.contains '$' && ["py","go","cs","kotlin"].contains c.lang then
    (dollarRecover c (fuel c) root).headD root
  else root

private def printKind (n : N) : String :=
  if n.k == "#goAuto" then "" else if isUnexpected n then "ERROR" else n.k

private def validChild (n : N) := !(n.k.startsWith "MISSING ") && n.k != "#skip" && n.k != "#goAuto"

private def peel : Nat → N → N
  | 0,n => n
  | f+1,n => match n.ns.filter validChild with | [a] => peel f a | _ => n

private def findNode (sel : String) : Nat → N → Option N
  | 0,_ => none
  | f+1,n => if n.named && printKind n == sel then some n else n.ns.findSome? (findNode sel f)

private def known (c : Ctx) (s : String) : Bool :=
  let js := "program identifier undefined statement_block expression_statement empty_statement debugger_statement variable_declaration variable_declarator lexical_declaration function_declaration generator_function_declaration class_declaration import_statement import_clause import_specifier named_imports namespace_import export_statement export_clause export_specifier if_statement else_clause switch_statement switch_body switch_case switch_default for_statement for_in_statement while_statement do_statement try_statement catch_clause finally_clause with_statement break_statement continue_statement return_statement throw_statement labeled_statement statement_identifier arguments formal_parameters assignment_expression augmented_assignment_expression arrow_function await_expression binary_expression call_expression class class_body class_heritage comment computed_property_name decorator false field_definition function_expression generator_function hash_bang_line identifier jsx_attribute jsx_closing_element jsx_element jsx_expression jsx_namespace_name jsx_opening_element jsx_self_closing_element jsx_text member_expression meta_property method_definition new_expression null number object object_pattern optional_chain pair pair_pattern parenthesized_expression private_property_identifier property_identifier regex regex_flags regex_pattern rest_pattern sequence_expression shorthand_property_identifier shorthand_property_identifier_pattern spread_element string string_fragment subscript_expression super template_string template_substitution ternary_expression this true unary_expression update_expression yield_expression array array_pattern assignment_pattern escape_sequence statement expression declaration pattern primary_expression"
  let ts := "abstract_class_declaration abstract_method_signature access_modifier accessibility_modifier ambient_declaration array_type as_expression assertion_signature call_signature conditional_type construct_signature constructor_type enum_assignment enum_body enum_declaration existential_type extends_clause extends_type_clause flow_maybe_type function_signature function_type generic_type implements_clause import_alias import_require_clause index_signature index_type_query interface_body interface_declaration internal_module intersection_type keyof_type literal_type lookup_type method_signature module named_tuple_member nested_identifier nested_type_identifier non_null_expression object_type omitting_type_annotation optional_parameter optional_type override_modifier parenthesized_type predefined_type property_signature public_field_definition readonly_type required_parameter rest_type satisfies_expression template_literal_type this_type tuple_type type type_alias_declaration type_annotation type_arguments type_assertion type_identifier type_parameter type_parameters type_predicate type_query union_type"
  let py := "module statement expression expression_statement block identifier attribute call argument_list parameters assignment augmented_assignment binary_operator boolean_operator comparison_operator not_operator unary_operator parenthesized_expression conditional_expression lambda lambda_parameters tuple list dictionary set pair with_item list_comprehension set_comprehension dictionary_comprehension generator_expression for_in_clause if_clause expression_list pattern_list keyword_argument splat_pattern list_splat dictionary_splat list_splat_pattern dictionary_splat_pattern default_parameter typed_parameter typed_default_parameter type generic_type subscript slice integer float true false none ellipsis string string_start string_content string_end escape_sequence interpolation concatenated_string comment function_definition class_definition if_statement elif_clause else_clause for_statement while_statement break_statement continue_statement pass_statement return_statement raise_statement assert_statement import_statement import_from_statement future_import_statement aliased_import dotted_name wildcard_import with_statement with_clause try_statement except_clause finally_clause print_statement print_chevron global_statement nonlocal_statement delete_statement decorated_definition decorator yield await async_function_definition match_statement case_clause pattern union_type"
  let cLikes := "translation_unit program source_file compilation_unit identifier type_identifier scoped_identifier field_identifier string_literal string_content number_literal comment line_comment block_comment expression_statement binary_expression unary_expression assignment_expression call_expression argument_list arguments function_declarator parameter_list parameter_declaration variable_declarator function_definition declaration init_declarator compound_statement primitive_type pointer_type pointer_declarator field_expression subscript_expression return_statement for_statement if_statement else_clause while_statement class_declaration class_specifier struct_specifier function_declaration block type_declaration import_declaration"
  let extra := match c.lang with
    | "rust" => "function_item call_expression macro_invocation macro_rule token_tree metavariable field_expression let_declaration integer_literal float_literal identifier type_identifier scoped_type_identifier line_comment block_comment match_expression reference_expression binary_expression unary_expression tuple_expression struct_expression impl_item struct_item enum_item parameters parameter primitive_type range_pattern expression_statement string_content"
    | "go" => "short_var_declaration expression_list int_literal float_literal interpreted_string_literal interpreted_string_literal_content selector_expression qualified_type package_identifier type_conversion_expression assignment_statement inc_statement field_declaration import_spec func_literal method_declaration selector_expression package_clause"
    | "java" => "method_invocation method_declaration formal_parameters formal_parameter field_access annotation local_variable_declaration field_declaration class_body object_creation_expression decimal_integer_literal decimal_floating_point_literal integral_type boolean_type void_type null_literal argument_list"
    | "html" => "document doctype element script_element style_element start_tag end_tag self_closing_tag tag_name attribute attribute_name attribute_value quoted_attribute_value text raw_text comment erroneous_end_tag entity"
    | "json" => "document object pair array string string_content escape_sequence number true false null comment"
    | "yaml" => "stream document block_node block_mapping block_mapping_pair block_sequence block_sequence_item flow_node flow_pair flow_mapping flow_sequence plain_scalar integer_scalar null_scalar boolean_scalar float_scalar string_scalar block_scalar double_quote_scalar single_quote_scalar alias anchor comment"
    | "css" => "stylesheet rule_set selectors block declaration class_selector pseudo_class_selector tag_name class_name id_name id_selector plain_value integer_value property_name color_value comment"
    | "bash" => "program command command_name word string raw_string simple_expansion variable_name variable_assignment subshell pipeline redirected_statement list comment"
    | _ => ""
  let words := if c.js then js ++ (if c.ts then " " ++ ts else "") else if c.py then py else
    if c.cc || ["java","go","rust","cs"].contains c.lang then cLikes ++ " " ++ extra else extra
  s == "" || s == "ERROR" || ((Ag.Lang.canon c.lang).bind Ag.Kinds.nodes).any (·.contains s) || (words.splitOn " ").contains s

private def select (c : Ctx) (root : N) (sel : Option String) : Except String N := do
  match sel with
  | none =>
    match root.ns.filter validChild with
    | [] => throw ("No AST root is detected. Please check the pattern source `" ++ cooked c ++ "`.")
    | [x] => return peel (fuel c) x
    | _ => throw ("Multiple AST nodes are detected. Please check the pattern source `" ++ cooked c ++ "`.")
  | some selector =>
    if let some n := findNode selector (fuel c) root then return n
    if !known c selector then throw ("Kind `" ++ selector ++ "` is invalid.")
    throw ("Fails to create Contextual pattern: selector `" ++ selector ++ "` matches no node in the context `" ++ cooked c ++ "`.")

private def resolve (lang pat : String) (sel : Option String) :=
  let c := ctx lang pat
  select c (tree c) sel

private def selOpt (selector : String) := if selector.isEmpty then none else some selector

private def errText (msg : String) :=
  "Error: Cannot parse query as a valid pattern.\nHelp: The pattern either fails to parse or contains error. Please refer to pattern syntax guide.\nSee also: https://ast-grep.github.io/guide/pattern-syntax.html\n\n✖ Caused by\n╰▻ " ++ msg ++ "\n\n"

/-- Distinguishes no selector from an explicitly supplied empty selector. -/
def validateWith (lang pat : String) (selector : Option String) : Option Ag.Types.Reply :=
  match resolve lang pat selector with
  | .error reason => some { err := errText reason, code := 8 }
  | .ok _ => none

def validate (lang pat selector : String) : Option Ag.Types.Reply := validateWith lang pat (selOpt selector)

/-- Offset of the node used as the matcher, in bytes of the unmodified input pattern. -/
def selected? (lang pat selector : String) : Option Ag.Types.Span :=
  (resolve lang pat (selOpt selector)).toOption.map fun n => ⟨n.lo,n.hi⟩

private def warningText :=
  "Warning: Pattern contains an ERROR node and may cause unexpected results.\nHelp: ast-grep parsed the pattern but it matched nothing in this run. Try using playground to refine the pattern.\nSee also: https://ast-grep.github.io/playground.html\n\n"

def warningWithSelector (lang pat selector : String) : String :=
  match resolve lang pat (selOpt selector) with
  | .ok n => if printKind n == "ERROR" && (nodeMeta (ctx lang pat) n).isNone then warningText else ""
  | _ => ""

def warning (lang pat : String) : String := warningWithSelector lang pat ""

private def style (color : Bool) (code s : String) :=
  if color then "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m" else s

private def pad (level : Nat) := String.ofList (List.replicate (2*level) ' ')

private def patternLines (c : Ctx) (color : Bool) (strictness : String) : Nat → Nat → N → List String
  | 0,_,_ => []
  | f+1,level,n =>
    let txt := cookedText c.lang (n.text c)
    let k := printKind n
    let namedOnly := ["ast","relaxed","signature"].contains strictness
    if namedOnly && !n.named then [] else
    match nodeMeta c n with
    | some name => [pad level ++ style color "3" "MetaVar" ++ " " ++ style color "1" name]
    | none =>
      let content := if strictness == "template" then (if n.ns.isEmpty then txt else style color "1" "(node)")
        else if n.named then style color "1" k ++ (if strictness != "signature" && n.ns.isEmpty && !txt.isEmpty then " " ++ txt else "")
        else txt
      (pad level ++ content) :: ((n.ns.filter validChild).flatMap (patternLines c color strictness f (level+1)))

private def ppPoint (s : String) (pos : Nat) :=
  let (row,col) := point s pos
  "(" ++ toString row ++ "," ++ toString col ++ ")"

private def syntaxLines (c : Ctx) (all color : Bool) : Nat → Nat → N → List String
  | 0,_,_ => []
  | f+1,d,n =>
    let field := if n.field == "" then "" else style color "3" n.field ++ ": "
    let line := pad d ++ field ++ style color "1" (printKind n) ++ " " ++ ppPoint c.src n.lo ++ "-" ++ ppPoint c.src n.hi
    line :: ((n.ns.filter (fun x => (all || x.named) && x.k != "MISSING source_file_token1")).flatMap (syntaxLines c all color f (d+1)))

private def sexp : Nat → N → String
  | 0,_ => ""
  | f+1,n =>
    let k := if n.k.startsWith "MISSING " && !n.named then "MISSING \"" ++ (n.k.drop 8).toString ++ "\"" else n.k
    let fld := if n.field == "" then "" else n.field ++ ": "
    let kids := (n.ns.filter (fun x => x.named || x.k.startsWith "MISSING ")).map (fun x => " " ++ sexp f x)
    fld ++ "(" ++ k ++ String.join kids ++ ")"

/-- Output to prepend to stderr. AST/CST/Sexp describe the raw context, before parsing a matcher. -/
def debugWith (lang pat format : String) (selector : Option String) (color := false) (strictness := "smart") : String :=
  let raw := ["ast","cst","sexp"].contains format
  let c := ctx lang pat raw
  let root := tree c
  if format == "sexp" then "Debug Sexp:\n" ++ sexp (fuel c) root ++ "\n"
  else if raw then
    "Debug " ++ format.toUpper ++ ":\n" ++ String.intercalate "\n" (syntaxLines c (format == "cst") color (fuel c) 0 root) ++ "\n\n"
  else match select c root selector with
    | .error _ => ""
    | .ok n => match patternLines c color strictness (fuel c) 0 n with
      | [] => "Pattern has no root node\n"
      | lines => "Debug Pattern:\n" ++ String.intercalate "\n" lines ++ "\n\n"

def debugWithSelector (lang pat format selector : String) (color := false) (strictness := "smart") : String :=
  debugWith lang pat format (selOpt selector) color strictness

def debug (lang pat format : String) : String := debugWith lang pat format none

end Ag.Debug
