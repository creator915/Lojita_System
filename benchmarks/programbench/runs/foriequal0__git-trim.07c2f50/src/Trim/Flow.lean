import Trim.Types
namespace Trim.Flow
open Trim.Types

-- Domain effects: callers never manipulate file descriptors or process handles.
inductive Request where
  | git (argv : List String)
  | emit (fd : Nat) (text : String)
  | statAge (file : String)
  | prompt
  | terminal
  | color
  | localConfig
  | cwd
  | pid

inductive Script (A : Type) where
  | done (value : A)
  | ask (q : Request) (next : Result → Script A)

def Script.bind {A B : Type} (p : Script A) (f : A → Script B) : Script B :=
  match p with
  | .done a => f a
  | .ask q k => .ask q (fun r => (k r).bind f)

def scriptMonad : Monad Script where
  pure := .done
  bind := Script.bind

def request (q : Request) : Script Result := .ask q .done

def git (args : List String) := request (.git args)

def emit (fd : Nat) (text : String) : Script Unit :=
  letI := scriptMonad
  do
    if !text.isEmpty then
      let _ ← request (.emit fd text)

def put (r : Result) : Script Unit :=
  letI := scriptMonad
  do
    emit 1 r.out
    emit 2 r.err

def finish (r : Result) : Script UInt32 :=
  letI := scriptMonad
  do
    put r
    return r.code

def lines (s : String) : List String := (s.splitOn "\n").filter (!·.isEmpty)
def strip (s : String) := s.trimAscii.toString

end Trim.Flow
