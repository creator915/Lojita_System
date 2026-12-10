import Surgeon.RegexChar
import Surgeon.RegexSyntax
namespace Surgeon.RegexCode
open Surgeon.RegexChar Surgeon.RegexSyntax

inductive Inst where
  | dead
  | accept
  | eat (p : Pred) (next : Nat)
  | check (t : Guard) (next : Nat)
  | split (first second : Nat)
  deriving Inhabited

structure Program where
  code : Array Inst
  entry : Nat
  deriving Inhabited

private inductive Job where
  | emit (e : Expr)
  | leftArm (a : Expr) (exitPc : Nat)
  | choice (other : Nat) (bodyFirst : Bool)
  | copies (a : Expr) (count : Nat)
  | options (a : Expr) (count exitPc : Nat) (greedy : Bool)
  | closeLoop (slot exitPc : Nat) (greedy optional : Bool)

private def splitTo (a b : Nat) (first : Bool) : Inst :=
  if first then .split a b else .split b a

private def tooBig := "compiled regex exceeds size limit"

-- Compile backwards from the continuation k. The explicit work stack avoids
-- recursion on the depth of long concatenations and bounds counted expansion.
private def build : Nat → List Job → Array Inst → Nat → Except String Program
  | 0, _, _, _ => .error tooBig
  | fuel+1, jobs, buf, k =>
    if buf.size > 100000 then .error tooBig else
    match jobs with
    | [] => .ok ⟨buf, k⟩
    | job :: tail =>
      match job with
      | .emit .empty => build fuel tail buf k
      | .emit (.eat p) => build fuel tail (buf.push (.eat p k)) buf.size
      | .emit (.assertion t) => build fuel tail (buf.push (.check t k)) buf.size
      | .emit (.cat a b) => build fuel (.emit b :: .emit a :: tail) buf k
      | .emit (.alt a b) => build fuel (.emit b :: .leftArm a k :: tail) buf k
      | .leftArm a exitPc => build fuel (.emit a :: .choice k true :: tail) buf exitPc
      | .choice other first => build fuel tail (buf.push (splitTo k other first)) buf.size
      | .emit (.rep a lo hi g) =>
        if lo > 100000 || hi.any (· > 100000) then .error tooBig else
        match hi with
        | some n => build fuel (.options a (n-lo) k g :: .copies a lo :: tail) buf k
        | none =>
          build fuel (.emit a :: .closeLoop buf.size k g (lo == 0) :: .copies a (lo-1) :: tail)
            (buf.push .dead) buf.size
      | .copies _ 0 => build fuel tail buf k
      | .copies a (n+1) => build fuel (.emit a :: .copies a n :: tail) buf k
      | .options _ 0 _ _ => build fuel tail buf k
      | .options a (n+1) exitPc g =>
        build fuel (.emit a :: .choice exitPc g :: .options a n exitPc g :: tail) buf k
      | .closeLoop slot exitPc g opt =>
        let inst := splitTo k exitPc g
        let buf := buf.setIfInBounds slot inst
        -- x* = (x+)? with two *distinct* split PCs. This matters if x can
        -- match empty: a single visited loop head would invert branch priority.
        if opt then build fuel tail (buf.push inst) buf.size else build fuel tail buf k

def assemble (e : Expr) : Except String Program := build 1000000 [.emit e] #[.accept] 0

end Surgeon.RegexCode
