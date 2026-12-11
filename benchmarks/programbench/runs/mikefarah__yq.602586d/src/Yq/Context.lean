import Yq.Types
import Yq.Expr
import Yq.Syntax
import Yq.Eval
import Yq.Builtins
import Yq.Codec
import Yq.Driver
import Yq.Json
import Yq.Shell
import Yq.Binary64
namespace Yq.Context
open Yq.Types Yq.Expr Yq.Driver

def needPrefix := "\x00yq:load\x00"

def arg? (args : List (List Item)) : Option Val := do
  let a ← args.head?
  let i ← a.head?
  return i.v

def emit (i : Item) (v : Val) : Results := .ok [{i with v}]

def deformat : String → Option String
  | "from_yaml" | "fromyaml" | "@yamld" | "from_json" | "fromjson" | "@jsond" => some "yaml"
  | "from_xml" | "fromxml" | "@xmld" => some "xml"
  | "from_csv" | "fromcsv" | "@csvd" => some "csv"
  | "from_tsv" | "fromtsv" | "@tsvd" => some "tsv"
  | "from_props" | "fromprops" | "@propsd" => some "props"
  | "from_toml" | "fromtoml" | "@tomld" => some "toml"
  | "from_ini" | "fromini" | "@inid" => some "ini"
  | "from_base64" | "@base64d" => some "base64"
  | "from_uri" | "@urid" => some "uri"
  | _ => none

def enformat : String → Option String
  | "@yaml" | "to_yaml" | "toyaml" => some "yaml"
  | "@json" | "to_json" | "tojson" => some "json"
  | "@xml" | "to_xml" | "toxml" => some "xml"
  | "@csv" | "to_csv" | "tocsv" => some "csv"
  | "@tsv" | "to_tsv" | "totsv" => some "tsv"
  | "@props" | "to_props" | "toprops" => some "props"
  | "@toml" | "to_toml" | "totoml" => some "toml"
  | "@ini" | "to_ini" | "toini" => some "ini"
  | "@base64" | "to_base64" => some "base64"
  | "@uri" | "to_uri" => some "uri"
  | "@shell" | "to_shell" => some "shell"
  | "to_lua" => some "lua"
  | _ => none

def loader : String → Option String
  | "load" => some "yaml"
  | "load_str" | "loadstr" | "strload" => some "string"
  | "load_xml" | "loadxml" => some "xml"
  | "load_props" | "loadprops" => some "props"
  | "load_csv" | "loadcsv" => some "csv"
  | "load_tsv" | "loadtsv" => some "tsv"
  | "load_base64" | "loadbase64" => some "base64"
  | "load_toml" | "loadtoml" => some "toml"
  | _ => none

def loadKey (w : Inputs) (p : String) : Except String String :=
  match w.reads.find? (fun (s,_) => s == .file p) with
  | none => .error (needPrefix ++ p)
  | some (_,r) => r.mapError (fun why => "failed to load " ++ p ++ ": " ++ why)

def unframe (file msg : String) : String :=
  let h := "bad file '" ++ file ++ "': "
  if msg.startsWith h then (msg.drop h.length).toString else msg

def dottedPath (p : List Val) : String :=
  p.foldl (fun s v => if v.tag == "!!int" then s ++ "[" ++ v.text ++ "]"
                       else (if s.isEmpty then "" else s ++ ".") ++ v.text) ""

def shuffled (seed : Nat) (xs : List Val) : List Val := Id.run do
  let mut a := xs.toArray
  let mut state := (seed % 2147483646) + 1
  for k in [:a.size-1] do
    let i := a.size-1-k
    state := (state * 48271) % 2147483647
    let j := state % (i+1)
    let v := a[i]?.getD nullV
    a := a.setIfInBounds i (a[j]?.getD nullV)
    a := a.setIfInBounds j v
  return a.toList

def useCodec (w : Inputs) (cfg : Settings) (op : String) (i : Item) (args : List (List Item)) :
    Option Results := Id.run do
  let av := arg? args
  if let some fmt := loader op then
    return some <| do
      if flag cfg "security-disable-file-ops" then throw "file operations have been disabled"
      let some v := av | throw ("'" ++ op ++ "' expects 1 arg but received none")
      let file := v.text
      let t ← loadKey w file
      if fmt == "string" then emit i (str t)
      else
        let ds ← (Codec.decode cfg fmt file t).mapError fun msg => "failed to load " ++ file ++ ": " ++ unframe file msg
        match ds with
        | [] => emit i emptyV
        | [d] => emit i d.v
        | _ => emit i (arr (ds.map Item.v))
  if let some fmt := enformat op then
    return some <| do
      let width := if op == "@json" then "0" else av.map Val.text |>.getD "2"
      let opts := [("indent",width),("unwrapScalar","false")] ++ cfg
      let raw ← Codec.encode opts fmt i.v
      let s := (if fmt == "yaml" && i.path.isEmpty then i.header else "") ++ raw
      let trim := (fmt == "json" && width == "0") || fmt == "csv" || fmt == "tsv"
      emit i (str (if trim then Codec.chopLF s else s))
  if let some fmt := deformat op then
    return some <| do
      let ds ← (Codec.decode cfg fmt "-" i.v.text).mapError (unframe "-")
      let some d := ds.head? | throw "EOF"
      emit i d.v
  if op == "shuffle" then
    if let .seq xs a := i.v then return some (emit i (.seq (shuffled (w.timeNs + a.row) xs) a))
    return some (.error ("node at path [" ++ dottedPath i.path ++ "] is not an array (it's a " ++ i.v.tag ++ ")"))
  if op == "env" || op == "strenv" then
    return some <| do
      if flag cfg "security-disable-env-ops" then throw "env operations have been disabled"
      let some v := av | throw ("'" ++ op ++ "' expects 1 arg but received none")
      let t := opt w.env v.text
      if op == "strenv" then emit i (str t)
      else if t.isEmpty then throw ("value for env variable '" ++ v.text ++ "' not provided in env()")
      else
        let ds ← (Codec.decode cfg "yaml" "-" t).mapError (unframe "-")
        emit i ((ds.head?.map Item.v).getD emptyV)
  if op == "system" then return some (.error "system operations are disabled, use --security-enable-system-operator to enable")
  if op == "error" then return some (.error ((av.getD i.v).text))
  if op == "split_doc" || op == "splitDoc" then return some (.ok [i])
  if op == "kind" && !i.v.ann.alias.isEmpty then return some (emit i (str "alias"))
  if (op == "tag" || op == "type") && !i.v.ann.alias.isEmpty then return some (emit i (str ""))
  if op == "length" && !i.v.ann.alias.isEmpty then return some (emit i (num 0))
  if op == "@sh" then return some (if i.v.tag == "!!str" then emit i (str (Shell.protect i.v.text))
                                    else .error ("cannot encode " ++ i.v.tag ++ " as URI, can only operate on strings. Please first pipe through another encoding operator to convert the value to a string"))
  if op == "tostring" || op == "to_string" then return some (do
    if i.v.kind == "scalar" then emit i (str i.v.text)
    else emit i (str ((if i.path.isEmpty then i.header else "") ++ Codec.chopLF (← Codec.encode [("unwrapScalar","false")] "yaml" i.v))))
  return none

def binary (op : String) (a b : Val) : Except String Val :=
  match Binary64.numericOp op a b with
  | some n => pure n
  | none => Builtins.binary op a b

def hooks (w : Inputs) (cfg : Settings) : Nat → Hooks
  | 0 => {binary := binary, basic := fun _ _ _ => some (.error "eval nesting limit exceeded")}
  | n+1 =>
    {binary := binary
     binaryAt := some (fun op l r => match Binary64.numericOp op l.v r.v with
       | some n => pure n
       | none => Builtins.binaryPaths op l.v r.v (dottedPath l.path) (dottedPath r.path))
     basic := fun op i args =>
       if op == "eval" then some (do
         let src := ((arg? args).getD i.v).text
         let e ← Syntax.parseWith (flag cfg "string-interpolation" true) src
         Eval.runWith (flag cfg "yaml-fix-merge-anchor-to-spec") (hooks w cfg n) e [i])
       else useCodec w cfg op i args <|> Builtins.basic cfg w.env op i args}

def reportError (src why : String) : String := Id.run do
  if why.startsWith "unknown operator: " then
    let op := (why.drop 18).toString
    let left := (src.splitOn op).headD ""
    let rest := (src.drop left.length).toString
    let lines := left.splitOn "\n"
    let col := (lines.getLast?.getD "").length + 1
    let display := (rest.take 16).toString ++ (if rest.length > 16 then "..." else "")
    return toString lines.length ++ ":" ++ toString col ++ ": lexer: invalid input text " ++ Json.quote display
  return why

def run (w : Inputs) (cfg : Settings) (src : String) (e : E) (ds : List Item) : Calc (List Item) :=
  match Eval.runWith (flag cfg "yaml-fix-merge-anchor-to-spec") (hooks w cfg 64) e ds with
  | .ok items => .ok items
  | .error why => if why.startsWith needPrefix && !flag cfg "security-disable-file-ops" then
                    let file := (why.drop needPrefix.length).toString
                    if w.reads.any (fun (s,_) => s == .file file) then .error (.fail "load evaluation failed")
                    else .error (.demand (.file file))
                  else .error (.fail (reportError src why))

end Yq.Context
