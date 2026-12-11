import Srgn.Types
import Srgn.Regex
import Srgn.LangLex
import Srgn.LangModel
namespace Srgn.LangPattern

open Srgn.Types Srgn.LangLex Srgn.LangModel

structure QAtom where
  off : Nat
  val : String
  quoted : Bool := false
  deriving Inhabited

inductive Form where
  | atom (a : QAtom)
  | tree (off : Nat) (alt : Bool) (inside : List Form)
  deriving Inhabited

def Form.off : Form → Nat
  | .atom a => a.off
  | .tree pos _ _ => pos

def Form.key : Form → String
  | .atom a => if a.quoted then "" else a.val
  | _ => ""

def loc (cs : Chars) (i : Nat) : Nat × Nat × Nat := Id.run do
  let mut row := 1
  let mut col := 1
  let mut bol := 0
  for j in [0:min i cs.size] do
    if ch cs j == '\n' then
      row := row+1
      col := 1
      bol := j+1
    else col := col + (ch cs j).utf8Size
  return (row,col,bol)

def queryErr (cs : Chars) (i : Nat) (msg : String) : String :=
  let (r,c,_) := loc cs i
  "Error: Error occurred while creating a tree-sitter query: Query error at " ++ toString r ++ ":" ++ toString c ++ ". " ++ msg ++ "\n"

def syntaxErr (cs : Chars) (i : Nat) :=
  let (_,c,b) := loc cs i
  let line := substr cs b (lineEnd cs b cs.size)
  queryErr cs i ("Invalid syntax:\n" ++ (if b ≥ cs.size then "Unexpected EOF" else
    line ++ "\n" ++ String.ofList (List.replicate (c-1) ' ') ++ "^"))

def queryStr (cs : Chars) (i : Nat) : Except String (String × Nat) := do
  let mut j := i+1
  let mut chars := #[]
  for _ in [j:cs.size] do
    if j ≥ cs.size then break
    let c := ch cs j
    if c == '"' then return (String.ofList chars.toList,j+1)
    if c == '\\' then
      let d := ch cs (j+1)
      chars := chars.push (if d == 'n' then '\n' else if d == 't' then '\t' else if d == 'r' then '\r' else d)
      j := j+2
    else
      chars := chars.push c
      j := j+1
  throw (syntaxErr cs i)

def forms (cs : Chars) (known : List String) : Except String (List Form) := do
  let mut stack : List (Nat × Bool × List Form) := []
  let mut acc := []
  let mut i := 0
  for _ in [0:cs.size] do
    if i ≥ cs.size then break
    let c := ch cs i
    if c.isWhitespace then i := i+1
    else if c == ';' then i := lineEnd cs i cs.size
    else if c == '(' || c == '[' then
      stack := (i,c == '[',acc) :: stack
      acc := []
      i := i+1
    else if c == ')' || c == ']' then
      let (p,a,prev) :: rest := stack | throw (syntaxErr cs i)
      if (c == ']') != a then throw (syntaxErr cs i)
      stack := rest
      acc := Form.tree p a acc.reverse :: prev
      i := i+1
    else if c == '"' then
      let (s,j) ← queryStr cs i
      acc := Form.atom ⟨i,s,true⟩ :: acc
      i := j
    else
      let j := scanTo cs (i+1) cs.size fun d => d.isWhitespace || [';', '(', '[', ')', ']', '"', '@'].contains d
      let val := substr cs i j
      if acc.isEmpty && stack.head?.any (fun entry => !entry.2.1) && val.toList.head?.any Char.isAlpha then
        let ty := (val.splitOn "/").getLast?.getD val
        if ty != "ERROR" && ty != "MISSING" && !known.contains ty then throw (queryErr cs i ("Invalid node type " ++ ty))
      acc := Form.atom ⟨i,val,false⟩ :: acc
      i := j
  if !stack.isEmpty then throw (syntaxErr cs cs.size)
  return acc.reverse

structure Term where
  form : Form
  field : String := ""
  caps : List String := []
  quant : String := ""
  anchored : Bool := false
  deriving Inhabited

structure Terms where
  pats : List Term := []
  conditions : List (List Form) := []
  absent : List String := []
  anchorEnd : Bool := false
  deriving Inhabited

def trimLast (s : String) := (s.dropEnd 1).toString
def uncap (s : String) := (s.drop 1).toString

def terms (fs : List Form) : Terms := Id.run do
  let mut ts : List Term := []
  let mut field := ""
  let mut anchorNext := false
  let mut conds := []
  let mut neg := []
  for f in fs do
    let k := f.key
    if k.startsWith "@" then
      if let t :: rest := ts then ts := {t with caps := uncap k :: t.caps} :: rest
    else if ["+","*","?"].contains k then
      if let t :: rest := ts then ts := {t with quant := k} :: rest
    else if k == "." then anchorNext := true
    else if k == ":" then
      if let t :: rest := ts then
        field := t.form.key
        ts := rest
    else if k.endsWith ":" then field := trimLast k
    else if k.startsWith "!" then neg := uncap k :: neg
    else
      if let .tree _ false (head :: args) := f then
        if head.key.startsWith "#" || head.key.startsWith "." then
          conds := (head :: args) :: conds
          continue
      ts := ⟨f,field,[], "",anchorNext⟩ :: ts
      field := ""
      anchorNext := false
  return ⟨ts.reverse,conds.reverse,neg,anchorNext⟩

def grammar (l : String) : String := match l with
  | "python" => "module comment string string_start string_end string_content escape_sequence interpolation format_expression format_specifier type_conversion identifier true false none integer float ellipsis class_definition function_definition decorated_definition decorator parameters default_parameter typed_parameter typed_default_parameter list_splat_pattern dictionary_splat_pattern positional_separator keyword_separator type generic_type union_type member_type constrained_type splat_type type_parameter import_statement import_from_statement future_import_statement relative_import dotted_name aliased_import wildcard_import import_prefix block expression_statement assignment augmented_assignment named_expression return_statement pass_statement break_statement continue_statement delete_statement raise_statement yield assert_statement global_statement nonlocal_statement if_statement elif_clause else_clause for_statement while_statement try_statement except_clause finally_clause with_statement with_clause with_item as_pattern match_statement case_clause lambda lambda_parameters attribute call argument_list keyword_argument subscript slice binary_operator boolean_operator comparison_operator unary_operator not_operator conditional_expression parenthesized_expression expression_list pattern_list tuple list dictionary set pair list_comprehension dictionary_comprehension set_comprehension generator_expression for_in_clause if_clause await list_splat dictionary_splat concatenated_string type_alias_statement expression primary_expression pattern"
  | "rust" => "source_file line_comment block_comment doc_comment outer_doc_comment_marker inner_doc_comment_marker identifier type_identifier field_identifier scoped_identifier scoped_type_identifier self super crate primitive_type lifetime label metavariable string_literal raw_string_literal char_literal boolean_literal integer_literal float_literal string_content escape_sequence function_item function_signature_item parameters parameter self_parameter return_type block struct_item enum_item union_item enum_variant enum_variant_list field_declaration field_declaration_list ordered_field_declaration_list visibility_modifier attribute_item inner_attribute_item attribute token_tree token_binding_pattern macro_invocation macro_definition macro_rule trait_item impl_item mod_item foreign_mod_item use_declaration use_as_clause scoped_use_list use_list use_wildcard extern_crate_declaration const_item static_item type_item associated_type let_declaration expression_statement declaration_list expression_item if_expression if_let_expression match_expression match_block match_arm match_pattern while_expression for_expression loop_expression return_expression break_expression continue_expression await_expression try_expression closure_expression closure_parameters unsafe_block async_block const_block call_expression arguments field_expression index_expression generic_function assignment_expression compound_assignment_expr binary_expression unary_expression reference_expression cast_expression tuple_expression array_expression struct_expression field_initializer_list field_initializer shorthand_field_initializer base_field_initializer parenthesized_expression range_expression unit_expression mutable_specifier function_modifiers type_arguments type_parameters type_parameter const_parameter lifetime_parameter trait_bounds where_clause where_predicate generic_type generic_type_with_turbofish reference_type pointer_type array_type tuple_type function_type bounded_type dynamic_type abstract_type bracketed_type associated_type_binding removed_trait_bound use_bounds"
  | "go" => "source_file package_clause package_identifier import_declaration import_spec import_spec_list dot blank_identifier identifier field_identifier type_identifier comment interpreted_string_literal raw_string_literal interpreted_string_literal_content raw_string_literal_content rune_literal escape_sequence int_literal float_literal imaginary_literal true false nil iota function_declaration method_declaration func_literal block parameter_list parameter_declaration variadic_parameter_declaration const_declaration const_spec var_declaration var_spec var_spec_list short_var_declaration type_declaration type_spec type_alias type_parameter_list type_parameter_declaration struct_type field_declaration field_declaration_list interface_type method_elem type_elem pointer_type array_type slice_type map_type channel_type function_type generic_type type_arguments qualified_type type_constraint expression expression_list expression_statement return_statement assignment_statement if_statement for_statement for_clause range_clause expression_switch_statement type_switch_statement select_statement expression_case type_case default_case communication_case send_statement receive_statement inc_statement dec_statement defer_statement go_statement goto_statement labeled_statement label_name break_statement continue_statement fallthrough_statement call_expression argument_list selector_expression index_expression slice_expression type_assertion_expression type_conversion_expression composite_literal literal_value keyed_element literal_element binary_expression unary_expression parenthesized_expression"
  | "c" => "translation_unit preproc_include preproc_def preproc_function_def preproc_call preproc_arg preproc_if preproc_ifdef preproc_else preproc_elif preproc_params comment string_literal system_lib_string concatenated_string string_content escape_sequence char_literal character number_literal identifier type_identifier field_identifier statement_identifier primitive_type sized_type_specifier storage_class_specifier type_qualifier macro_type_specifier type_descriptor pointer_declarator array_declarator abstract_pointer_declarator parenthesized_declarator init_declarator function_declarator parameter_list parameter_declaration variadic_parameter declaration type_definition enum_specifier enumerator_list enumerator struct_specifier union_specifier field_declaration_list field_declaration bitfield_clause function_definition compound_statement expression_statement expression call_expression argument_list field_expression parenthesized_expression subscript_expression assignment_expression update_expression binary_expression unary_expression pointer_expression sizeof_expression alignof_expression cast_expression conditional_expression comma_expression initializer_list initializer_pair designated_initializer return_statement break_statement continue_statement if_statement else_clause switch_statement case_statement while_statement do_statement for_statement goto_statement labeled_statement null true false"
  | "csharp" => "compilation_unit using_directive identifier qualified_name alias_qualified_name generic_name predefined_type nullable_type array_type implicit_type type_argument_list type_parameter_list namespace_declaration file_scoped_namespace_declaration declaration_list class_declaration interface_declaration enum_declaration enum_member_declaration_list enum_member_declaration struct_declaration record_declaration delegate_declaration field_declaration variable_declaration variable_declarator local_declaration_statement property_declaration accessor_list accessor_declaration method_declaration constructor_declaration destructor_declaration parameter_list parameter type_parameter modifier attribute_list attribute attribute_argument_list attribute_argument block comment string_literal verbatim_string_literal raw_string_literal interpolated_string_expression interpolation interpolation_start interpolation_quote string_content interpolated_string_text interpolation_brace escape_sequence character_literal integer_literal real_literal boolean_literal null_literal expression_statement assignment_expression invocation_expression member_access_expression element_access_expression argument_list argument arrow_expression_clause return_statement if_statement for_statement foreach_statement while_statement do_statement using_statement switch_statement try_statement catch_clause finally_clause binary_expression unary_expression lambda_expression object_creation_expression initializer_expression"
  | "typescript" => "program comment hash_bang_line string template_string template_substitution string_fragment escape_sequence regex regex_pattern regex_flags identifier property_identifier type_identifier shorthand_property_identifier shorthand_property_identifier_pattern private_property_identifier statement_identifier nested_identifier number true false null undefined this super import import_statement import_clause namespace_import named_imports import_specifier import_alias import_require_clause export_statement export_clause export_specifier namespace_export class_declaration abstract_class_declaration class class_body class_heritage extends_clause implements_clause enum_declaration enum_body enum_assignment interface_declaration interface_body extends_type_clause type_alias_declaration internal_module module ambient_declaration function_declaration function_expression generator_function generator_function_declaration function_signature arrow_function formal_parameters required_parameter optional_parameter method_definition method_signature abstract_method_signature public_field_definition property_signature lexical_declaration variable_declaration variable_declarator statement_block expression_statement return_statement try_statement catch_clause finally_clause throw_statement if_statement else_clause for_statement for_in_statement while_statement do_statement switch_statement switch_body switch_case break_statement continue_statement call_expression new_expression member_expression subscript_expression arguments parenthesized_expression binary_expression unary_expression ternary_expression assignment_expression augmented_assignment_expression update_expression await_expression yield_expression as_expression satisfies_expression non_null_expression array object pair array_pattern object_pattern rest_pattern spread_element decorator accessibility_modifier predefined_type type_annotation type_arguments type_parameters type_parameter generic_type union_type intersection_type object_type array_type tuple_type function_type literal_type type_query lookup_type nested_type_identifier"
  | _ => "config_file body block block_start block_end identifier attribute expression variable_expr get_attr string_lit numeric_lit bool_lit null_lit literal_value quoted_template heredoc_template template_literal template_interpolation template_directive template_expr quoted_template_start quoted_template_end heredoc_start heredoc_identifier heredoc_end interpolation_start interpolation_end function_call function_arguments operation binary_operation unary_operation conditional collection_value object object_elem tuple index splat full_splat attr_splat for_expr for_tuple_expr for_object_expr for_intro"
  
def splitType (k : String) := (k.splitOn "/").getLast?.getD k

def validate (cs : Chars) (known : List String) (fields : List String) :
    Nat → List Form → Except String Unit
  | 0, _ => throw (syntaxErr cs cs.size)
  | fuel+1, fs => do
    for f in fs do
      if let .tree p alt ins := f then
        if ins.isEmpty then throw (syntaxErr cs (p+1))
        let h := ins.head?.getD default
        let k := h.key
        if !alt && !k.isEmpty && !k.startsWith "#" && !k.startsWith "." then
          let ty := splitType k
          if ty != "_" && ty != "ERROR" && ty != "MISSING" && !known.contains ty then
            throw (queryErr cs h.off ("Invalid node type " ++ ty))
        if !k.startsWith "#" && !k.startsWith "." then
          let rest := if alt || k.isEmpty then ins else ins.drop 1
          for it in rest do
            if it.key.endsWith ":" && !fields.contains (trimLast it.key) then
              throw (queryErr cs it.off ("Invalid field name " ++ trimLast it.key))
          validate cs known fields fuel rest

def fieldNames :=
  "name function arguments parameters argument parameter body value path pattern left right operand object field property return_type returns type type_parameters type_arguments result receiver condition consequence alternative initializer declarator definition attribute module_name alias superclasses source declaration label visibility modifiers parameter_type tag accessors key module trait bounds generic_type import list index operator start end increment update kind scope type_params macro method subscript return annotation format_specifier cause optional target function_name".splitOn " "

-- Capture names used by predicates belong to the query (not to the input
-- program). Check those references even when the input has no matching nodes.
def checkRefs (cs : Chars) (fs : List Form) : Except String Unit := do
  let mut work := fs.map (fun f => (false,f))
  let mut names := []
  let mut refs := []
  for _ in [0:cs.size+1] do
    let (pred,f) :: todo := work | break
    work := todo
    match f with
    | .atom a =>
      if !a.quoted && a.val.startsWith "@" then
        let name := uncap a.val
        if name.isEmpty then throw (syntaxErr cs (a.off+1))
        if pred then refs := (a.off+1,name) :: refs else names := name :: names
    | .tree _ _ xs =>
      let key := (xs.head?.getD default).key
      let p := pred || key.startsWith "#" || (key.startsWith "." && key != ".")
      work := xs.map (fun x => (p,x)) ++ work
  for (pos,name) in refs.reverse do
    if !names.contains name then throw (queryErr cs pos ("Invalid capture name " ++ name))

def valueOf : Form → String
  | .atom a => a.val
  | _ => ""

def predicateError (args : List Form) : Option String := Id.run do
  let some hd := args.head? | return none
  let name := uncap hd.key
  let xs := args.drop 1
  let n := xs.length
  if ["set!", "is?", "is-not?"].contains name then
    if n < 1 || n > 3 then
      return some s!"Wrong number of arguments to {name} predicate. Expected 1 to 3, got {n}."
    let mut cap := false
    let mut literals := 0
    for x in xs do
      if x.key.startsWith "@" then
        if cap then return some s!"Invalid arguments to {name} predicate. Unexpected second capture name {x.key}"
        cap := true
      else
        literals := literals+1
        if literals > 2 then return some s!"Invalid arguments to {name} predicate. Unexpected third argument @{valueOf x}"
    if literals == 0 then return some s!"Invalid arguments to {name} predicate. Missing key argument"
    return none
  let pred := if ["eq?","not-eq?","any-eq?","any-not-eq?"].contains name then "#eq?"
      else if ["match?","not-match?","any-match?","any-not-match?"].contains name then "#match?"
      else if ["any-of?","not-any-of?"].contains name then "#any-of?" else ""
  if pred.isEmpty then return none
  if (pred == "#any-of?" && n == 0) || (pred != "#any-of?" && n != 2) then
    let needed := if pred == "#any-of?" then "at least 1" else "2"
    return some s!"Wrong number of arguments to {pred} predicate. Expected {needed}, got {n}."
  let x := xs.head?.getD default
  if !x.key.startsWith "@" then
    return some s!"First argument to {pred} predicate must be a capture name. Got literal \"{valueOf x}\"."
  if pred == "#any-of?" then
    for y in xs.drop 1 do
      if y.key.startsWith "@" then return some s!"Arguments to {pred} predicate must be literals. Got capture {y.key}."
  if pred == "#match?" then
    let y := xs[1]?.getD default
    if y.key.startsWith "@" then return some s!"Second argument to {pred} predicate must be a literal. Got capture {y.key}."
    let pat := valueOf y
    if ["(?=", "(?!", "(?<=", "(?<!", "(?>"].any (fun x => pat.contains x) ||
        (Srgn.Regex.compile pat false).isOk == false then return some s!"Invalid regex '{pat}'"
  return none

def checkPred (cs : Chars) (pos : Nat) (f : Form) : Except String Unit := do
  let (_,_,bol) := loc cs pos
  let mut stack := [f]
  for _ in [0:cs.size+1] do
    let p :: ps := stack | break
    stack := ps
    if let .tree _ _ xs := p then
      if (xs.head?.getD default).key.startsWith "#" then
        if let some msg := predicateError xs then throw (queryErr cs bol ("Invalid predicate: " ++ msg))
      else stack := xs ++ stack

def parseQuery (l : String) (q : Chars) : Except String Terms := do
  let known := (grammar l).splitOn " "
  let fs ← forms q known
  validate q known fieldNames (q.size+2) fs
  checkRefs q fs
  for f in fs do
    checkPred q f.off f
    if let .atom a := f then
      if !a.quoted && !(a.val.startsWith "@" || ["?","+","*","_", "."].contains a.val) then throw (syntaxErr q a.off)
  return terms fs

end Srgn.LangPattern
