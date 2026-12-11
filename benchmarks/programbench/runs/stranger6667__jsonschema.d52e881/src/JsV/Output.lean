import JsV.Types
namespace JsV.Output
open JsV.Types

def errorValue : List String → J
  | [s] => .str s
  | xs => .arr (xs.map J.str)
def fields (n : Node) : List (String × J) :=
  [("evaluationPath",.str n.loc.ev),("instanceLocation",.str n.loc.inst),
   ("schemaLocation",.str (n.loc.base ++ (if n.loc.base.isEmpty then "" else "#") ++ n.loc.ptr)),("valid",.bool n.valid)] ++
  (match n.ann with
  | some v => [(if n.valid then "annotations" else "droppedAnnotations", v)]
  | none => []) ++
  (if n.errors.isEmpty then [] else [("errors",.obj (n.errors.map fun (k,es) => (k,errorValue es)))])
def hierarchical : Nat → Node → J
  | 0,n => .obj (fields n)
  | m+1,n => .obj (fields n ++ (if n.kids.isEmpty then [] else [("details",.arr (n.kids.map (hierarchical m)))]))
def flat : Nat → Node → List J
  | 0, n => [.obj (fields n)]
  | m+1,n => .obj (fields n) :: n.kids.flatMap (flat m)
def payload (style : String) (n : Node) : J :=
  if style == "hierarchical" then hierarchical 2048 n
  else if style == "list" then .obj [("details",.arr (flat 2048 n)),("valid",.bool n.valid)]
  else .obj [("valid",.bool n.valid)]
def line (schema : String) (inst : Option String) (style : String) (errorsOnly : Bool) (n : Node) : String :=
  if errorsOnly && n.valid then ""
  else if style == "text" then
    match inst with
    | none => (if n.valid then "Schema is valid" else "Schema is invalid. Error: " ++ n.msgs.headD "") ++ "\n"
    | some name => if n.valid then name ++ " - VALID\n" else name ++ " - INVALID. Errors:\n" ++
      String.join (n.msgs.zipIdx.map fun (m,i) => toString (i+1) ++ ". " ++ m ++ "\n")
  else (J.obj ([("schema",.str schema),("output",.str style),("payload",payload style n)] ++
    (match inst with | some s => [("instance",.str s)] | none => []))).render ++ "\n"

end JsV.Output
