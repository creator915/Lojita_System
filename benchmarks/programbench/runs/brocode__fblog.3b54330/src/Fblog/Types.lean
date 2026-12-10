import Std.Data.TreeMap.Basic
namespace Fblog.Types

inductive J where
  | null
  | bool (b : Bool)
  | num (s : String)
  | str (s : String)
  | arr (xs : List J)
  | obj (ps : List (String × J))
  deriving Inhabited

def J.pairs : J → List (String × J)
  | .obj ps => ps
  | _ => []

def J.get? (v : J) (k : String) : Option J :=
  match v with
  | .obj ps => (ps.find? (fun p => p.1 == k)).map Prod.snd
  | .arr xs => k.toNat?.bind fun n => xs[n]?
  | _ => none

def J.get (v : J) (k : String) := (v.get? k).getD .null

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def escapeC (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ => if c.toNat == 8 then "\\b" else if c.toNat == 12 then "\\f"
         else if c.toNat < 32 then String.ofList ['\\','u','0','0',hexDigit (c.toNat/16),hexDigit (c.toNat%16)] else String.singleton c

def quote (s : String) := "\"" ++ String.join (s.toList.map escapeC) ++ "\""

def J.jsonAux : Nat → J → String
  | 0, _ => "null"
  | _+1, .null => "null"
  | _+1, .bool b => if b then "true" else "false"
  | _+1, .num s => s
  | _+1, .str s => quote s
  | n+1, .arr xs => "[" ++ String.intercalate "," (xs.map (J.jsonAux n)) ++ "]"
  | n+1, .obj ps => "{" ++ String.intercalate "," (ps.map fun (k,v) => quote k ++ ":" ++ J.jsonAux n v) ++ "}"

def J.json := J.jsonAux 160

def J.asText (v : J) := match v with
  | .str s => s
  | _ => v.json

def defaultMain : String := "{{bold(fixed_size 19 fblog_timestamp)}} {{level_style (uppercase (fixed_size 5 fblog_level))}}:{{#if fblog_prefix}} {{bold(cyan fblog_prefix)}}{{/if}} {{fblog_message}}"
def defaultAdditional : String := "{{bold (color_rgb 150 150 150 (min_size 25 key))}}: {{value}}"

structure Opts where
  messageKeys : List String := ["short_message","msg","message"]
  timeKeys : List String := ["timestamp","time","@timestamp"]
  levelKeys : List String := ["level","severity","log.level","loglevel"]
  levelMap : List (String × String) := []
  additional : List String := []
  excluded : List String := []
  dumpAll : Bool := false
  withPrefix : Bool := false
  substitute : Bool := false
  contextKey : Option String := none
  placeholderFormat : Option String := none
  mainFmt : String := defaultMain
  additionalFmt : String := defaultAdditional
  filter : Option String := none
  printLua : Bool := false
  noImplicit : Bool := false
  nowMillis : Nat := 1800000000000
  deriving Inhabited

structure Emission where
  out : String := ""
  err : String := ""
  fatal : Option (String × String) := none

end Fblog.Types
