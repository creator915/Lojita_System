import Fine.Types
import Fine.Script
import Fine.Support
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
namespace Fine.Engine
open Fine.Types Fine.Script Fine.Support LojitaCtx.Posix

structure Ops where
  launch : Plan → Env → Bench → String → Option String → F (Except String Sample)
  calibrate : Plan → Env → F (Except String Sample)
  header : Plan → Nat → Bench → String
  timing : Plan → Result → String
  warnings : Plan → Result → String
  summary : Plan → List Result → String × String
  exportData : Plan → List Result → String → String

inductive Phase where
  | start | next | setup | iter (warm : Bool) (i : Nat) | cleanup | finish (code : UInt32)
  deriving Inhabited

structure State where
  phase : Phase := .start
  jobs : List Out := []
  rest : List Bench := []
  current : Bench := default
  target : Nat := 0
  count : Nat := 0
  samplesRev : List Sample := []
  resultsRev : List Result := []
  overhead : Sample := default

def fail (s : State) (msg : String) : State :=
  { s with jobs := [.display 2 msg], phase := .finish 1 }

def hook (ops : Ops) (plan : Plan) (env : Env) (ben : Bench)
    (which : String) (cmd : Option String) : F (Option String) := do
  let some cmd := cmd | return none
  let res ← ops.launch plan env ben cmd none
  match res with
  | .ok v => if v.exitCode == 0 then return none
  | _ => pure ()
  return some ("Error: The " ++ which ++ " command terminated with a non-zero exit code. Append ' || true' to the command if you are sure that this can be ignored.\n")

def runFailure (warm : Bool) (i : Nat) (code : Int) : String :=
  let what := if warm then "warmup" else "benchmark"
  let when_ := if i == 0 then "the first " ++ what ++ " run" else what ++ " iteration " ++ toString i
  let why := if code < 0 then "The process has been terminated by a signal"
             else "Command terminated with non-zero exit code " ++ toString code
  "Error: " ++ why ++ " in " ++ when_ ++ ". Use the '-i'/'--ignore-failure' option if you want to ignore this. Alternatively, use the '--show-output' option to debug what went wrong.\n"

def correct (base run : Sample) : Sample :=
  {run with realNs := run.realNs - base.realNs, userNs := run.userNs - base.userNs,
            sysNs := run.sysNs - base.sysNs,
            exitCode := if run.exitCode < 0 then 128 - run.exitCode else run.exitCode}

def orderedExports (plan : Plan) : List (String × String) :=
  ["asciidoc","json","csv","markdown","orgmode"].flatMap fun k => plan.exports.filter fun p => p.1 == k

def outputFiles (ops : Ops) (plan : Plan) (rs : List Result) (stdoutOnly : Bool) : List Out :=
  (orderedExports plan).flatMap fun (format,file) =>
    if stdoutOnly != (file == "-") then [] else
    let n := ((rs.head?.map Result.bench).getD default).params.length
    if let some bad := rs.find? (fun r => format == "csv" && r.bench.params.length != n) then
      let err := Out.failed ("Error: CSV error: found record with " ++ toString (8 + bad.bench.params.length)
                 ++ " fields, but the previous record has " ++ toString (8 + n) ++ " fields\n")
      if stdoutOnly then [.display 1 "\n",err] else [err]
    else
      let data := ops.exportData plan rs format
      if stdoutOnly then [.display 1 ("\n" ++ data ++ "\n")] else [.save file data]

-- measured iteration duration includes preparation and conclusion for choosing
-- the automatic run count; only the timed command contributes to statistics.
def targetRuns (plan : Plan) (ns : Nat) : Nat :=
  match plan.runs with
  | some n => n
  | none =>
    let want := max plan.minRuns ((3000000000 + ns / 2) / max 1 ns)
    min (max 1 want) (plan.maxRuns.getD (max 1 want))

def nextIter (ops : Ops) (plan : Plan) (env : Env) (s : State)
    (warm : Bool) (i : Nat) : F State := do
  let t₀ ← clock
  if let some msg ← hook ops plan env s.current "preparation" s.current.prepare then return fail s msg
  let iteration := (if warm then "warmup-" else "") ++ toString i
  let measured ← ops.launch plan env s.current s.current.cmd (some iteration)
  if let .error msg := measured then return fail s msg
  let v := measured.toOption.getD default
  let v' := correct s.overhead v
  if v'.exitCode != 0 && !plan.ignoreAll && !plan.ignoreCodes.contains v'.exitCode then
    return fail s (runFailure warm i v.exitCode)
  if let some msg ← hook ops plan env s.current "conclusion" s.current.conclude then return fail s msg
  if warm then
    if i + 1 < plan.warmup then return { s with phase := .iter true (i+1) }
    return { s with phase := .iter false 0 }
  let t₁ ← clock
  let target := if i == 0 then targetRuns plan (t₁ - t₀) else s.target
  if target == 0 then return {s with phase := .iter false (i+1), target}
  let rev := v' :: s.samplesRev
  if i + 1 < target then
    return { s with samplesRev := rev, phase := .iter false (i+1), target }
  let res : Result := ⟨s.current,rev.reverse⟩
  let msgs := [Out.display 1 (ops.timing plan res), Out.display 2 (ops.warnings plan res)]
  return { s with phase := .cleanup, jobs := msgs, samplesRev := [],
                   resultsRev := res :: s.resultsRev }

def run (ops : Ops) (plan : Plan) (env : Env) : PosixMachine CoreCaps State UInt32 :=
  { init := { rest := plan.benches }
    step := fun s => do
      if let j :: js := s.jobs then
        match ← advance j js with
        | .ok jobs => return .inl { s with jobs }
        | .error msg =>
          if let .finish 1 := s.phase then return .inr 1
          return .inl (fail s msg)
      match s.phase with
      | .start =>
        match ← ops.calibrate plan env with
        | .error msg => return .inl (fail s msg)
        | .ok overhead => return .inl {s with overhead, phase := .next}
      | .next =>
        match s.rest with
        | [] =>
          let results := s.resultsRev.reverse
          let (out,err) := ops.summary plan results
          return .inl { s with phase := .finish 0,
                               jobs := [.display 1 out, .display 2 err] ++ outputFiles ops plan results true }
        | current :: rest =>
          let count := s.count + 1
          return .inl { s with rest, current, phase := .setup, count, target := 0,
                               jobs := [.display 1 (ops.header plan count current)] }
      | .setup =>
        if let some msg ← hook ops plan env s.current "setup" s.current.setup then return .inl (fail s msg)
        return .inl { s with phase := .iter (plan.warmup > 0) 0 }
      | .iter warm i => return .inl (← nextIter ops plan env s warm i)
      | .cleanup =>
        if let some msg ← hook ops plan env s.current "cleanup" s.current.cleanup then return .inl (fail s msg)
        return .inl { s with phase := .next, jobs := outputFiles ops plan s.resultsRev.reverse false }
      | .finish code => return .inr code }

end Fine.Engine
