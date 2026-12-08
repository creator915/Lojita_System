#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

ORCH="$ROOT/.lojita/lojita-orch"
SANDBOX="$ROOT/.lojita/orch-e2e-sandbox"
rm -rf "$SANDBOX"
mkdir -p "$SANDBOX/prompts" "$SANDBOX/branches"

cleanup() {
  rm -rf "$SANDBOX"
}
trap cleanup EXIT

echo "=== [0] Ensure kerneld & static ELF ==="
.lake/build/bin/lojita-kernel-cli ping --sock .lojita/kerneld.sock
test -x "$ORCH"

echo "=== [1] Shared Spec Module (using LojitaKernel.Kernel) ==="
cat > "$SANDBOX/TaskSpec.lean" <<'EOF'
import LojitaKernel.Kernel

namespace OrchE2E.TaskSpec
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel

def taskP0 : Task.{0} :=
  ⟨Nat → Nat, fun _ => True, fun f => ∀ n, f n = n + 1⟩

def taskP0V2 : Task.{0} :=
  ⟨Nat → Nat, fun _ => True, fun f => ∀ n, f n = n + 2⟩

def taskP1Good : Task.{0} :=
  ⟨Nat → Nat, fun _ => True, fun f => ∀ n, f n = 2 * n⟩

def taskCoupledBad : Task.{0} :=
  Coupled (I := Bool)
    (fun b => if b then ⟨Nat, fun _ => True, fun x => x = 0⟩
              else ⟨Nat, fun _ => True, fun x => x = 1⟩)
    ⟨Nat, fun _ => True, fun y => y = 0 ∧ y = 1⟩
    (fun cs => cs true)

end OrchE2E.TaskSpec
EOF

"$ORCH" verify --dep LojitaKernel/Kernel.lean "$SANDBOX/TaskSpec.lean"

echo "=== [2] Gate Check: Fake Refutation MUST Be Rejected ==="
cat > "$SANDBOX/FakeRefute.lean" <<'EOF'
namespace OrchE2E.FakeRefute
theorem notARefute : 1 = 1 := rfl
end OrchE2E.FakeRefute
EOF

if "$ORCH" verify-refute "$SANDBOX/FakeRefute.lean" OrchE2E.FakeRefute.notARefute 2>/dev/null; then
  echo "ERROR: Fake refutation was wrongly accepted!"
  exit 1
fi
echo "OK: Fake refutation rejected by Lean kernel gate."

echo "=== [3] Scenario A1: Persistent Node A Solves P0 ==="
"$ORCH" init "$SANDBOX/root"
"$ORCH" init "$SANDBOX/nodeA"

cat > "$SANDBOX/prompts/solve_p0.txt" <<'EOF'
SESSION_OUT ses-nodeA-v1
WRITE_FILE src/SolveP0.lean
import LojitaKernel.Kernel
import OrchE2E.TaskSpec

namespace OrchE2E.SolveP0
open LojitaKernel.Kernel OrchE2E.TaskSpec

def solP0 : Sol taskP0 := ⟨fun n => n + 1, trivial, fun _ => rfl⟩
def seqP0 : SeqPro.{0} := solvePro taskP0 solP0

end OrchE2E.SolveP0
EOF_FILE
EOF

OUT_A1="$("$ORCH" wake --mode fresh --backend mock \
  --dep LojitaKernel/Kernel.lean --dep "$SANDBOX/TaskSpec.lean" \
  "$SANDBOX/nodeA" P0 "$SANDBOX/prompts/solve_p0.txt")"
echo "$OUT_A1"
echo "$OUT_A1" | grep -q "WON_SOLVED branch=wake mod=OrchE2E.SolveP0"
echo "$OUT_A1" | grep -q "session=ses-nodeA-v1"

echo "=== [4] Scenario A2: Parallel Forward vs Backward Race + Group SIGKILL ==="
MARKER="lojita_e2e_grandchild_$$"

cat > "$SANDBOX/prompts/slow_forward.txt" <<EOF
SPAWN_GRANDCHILD $MARKER
SLEEP 30
WRITE_FILE src/NeverReached.lean
namespace OrchE2E.NeverReached
theorem ok : 1 = 1 := rfl
end OrchE2E.NeverReached
EOF_FILE
EOF

cat > "$SANDBOX/prompts/fast_refute.txt" <<'EOF'
ROLE refute
WITNESS OrchE2E.RefuteBad.refuteCoupledBad
WRITE_FILE src/RefuteBad.lean
import LojitaKernel.Kernel
import OrchE2E.TaskSpec

namespace OrchE2E.RefuteBad
open LojitaKernel.Kernel OrchE2E.TaskSpec

theorem refuteCoupledBad : Sol taskCoupledBad → False := by
  intro ⟨_, _, _, hBad⟩
  exact Nat.zero_ne_one (hBad.1.symm.trans hBad.2)

end OrchE2E.RefuteBad
EOF_FILE
EOF

cat > "$SANDBOX/branches/fwd.conf" <<EOF
name=fwd_solve
role=solve
kind=empty
backend=mock
prompt=$SANDBOX/prompts/slow_forward.txt
EOF

cat > "$SANDBOX/branches/bwd.conf" <<EOF
name=bwd_refute
role=refute
kind=empty
backend=mock
prompt=$SANDBOX/prompts/fast_refute.txt
witness=OrchE2E.RefuteBad.refuteCoupledBad
spec=LojitaKernel.Kernel.Sol OrchE2E.TaskSpec.taskCoupledBad
EOF

set +e
OUT_RACE="$("$ORCH" race --timeout 10000 \
  --dep LojitaKernel/Kernel.lean --dep "$SANDBOX/TaskSpec.lean" \
  "$SANDBOX/root" CoupledBad "$SANDBOX/branches/fwd.conf" "$SANDBOX/branches/bwd.conf")"
RACE_RC=$?
set -e
echo "race rc=$RACE_RC out=$OUT_RACE"
test "$RACE_RC" -eq 2
echo "$OUT_RACE" | grep -q "WON_REFUTED branch=bwd_refute mod=OrchE2E.RefuteBad"

# Verify grandchild process in the killed branch's process group is GONE!
sleep 0.1
if ps -ef | grep -v grep | grep -q "$MARKER"; then
  echo "ERROR: Grandchild process $MARKER survived SIGKILL!"
  exit 1
fi
echo "OK: Grandchild process group cleanly reaped (0 orphans)."

# Verify temp empty-node dirs are completely cleaned!
TMP_COUNT="$(find "$SANDBOX/root/.node/tmp" -mindepth 1 | wc -l)"
test "$TMP_COUNT" -eq 0
echo "OK: Temp empty-node dirs cleaned (count=$TMP_COUNT)."

echo "=== [5] Scenario A3: Refutation Short-Circuit (0 Backend Spawns) ==="
set +e
OUT_BLOCK1="$("$ORCH" wake --backend mock "$SANDBOX/root" CoupledBad "$SANDBOX/prompts/slow_forward.txt")"
RC_B1=$?
OUT_BLOCK2="$("$ORCH" wake --backend mock --premise CoupledBad "$SANDBOX/root" DownstreamQ "$SANDBOX/prompts/slow_forward.txt")"
RC_B2=$?
set -e
echo "block1 rc=$RC_B1 out=$OUT_BLOCK1"
echo "block2 rc=$RC_B2 out=$OUT_BLOCK2"
test "$RC_B1" -eq 3
test "$RC_B2" -eq 3
echo "$OUT_BLOCK1" | grep -q "BLOCKED refuted_key=CoupledBad"
echo "$OUT_BLOCK2" | grep -q "BLOCKED refuted_key=CoupledBad"

echo "=== [6] Scenario A4: Preserve Node A Seal & Merge Valid P1 via realizes_vcomp ==="
cat > "$SANDBOX/MergeValid.lean" <<'EOF'
import LojitaKernel.Kernel
import OrchE2E.TaskSpec
import OrchE2E.SolveP0

namespace OrchE2E.MergeValid
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel OrchE2E.TaskSpec OrchE2E.SolveP0

def solP1 : Sol taskP1Good := ⟨fun n => 2 * n, trivial, fun _ => rfl⟩

def taskCombined : Task.{0} :=
  ⟨Nat → Nat, fun _ => True, fun f => ∀ n, f n = 2 * (n + 1)⟩

def composeP0P1 : SeqPro.{0} :=
  transportPro taskP0 taskCombined (fun f n => solP1.1 (f n))
    (fun _ _ => trivial)
    (fun f _ hf n => by dsimp only; rw [hf n, solP1.2.2 (n + 1)])

theorem combined_realizes :
    Realizes (vcompProf seqP0 composeP0P1) Boundary.empty (Boundary.unit taskCombined)
      (fun _ _ => .up ⟨fun n => solP1.1 (solP0.1 n), trivial, fun n => by dsimp only; rw [solP0.2.2 n, solP1.2.2 (n + 1)]⟩) :=
  realizes_vcomp (realizes_seqPro _ _ _) (realizes_seqPro _ _ _)

end OrchE2E.MergeValid
EOF

"$ORCH" ledger-put-solved \
  --dep LojitaKernel/Kernel.lean \
  --dep "$SANDBOX/TaskSpec.lean" \
  --dep "$SANDBOX/nodeA/src/SolveP0.lean" \
  "$SANDBOX/root" CombinedQ "$SANDBOX/MergeValid.lean"

echo "=== [7] Scenario B: Persistent Node A Resume + transportPro ==="
cat > "$SANDBOX/prompts/transport_p0.txt" <<'EOF'
REQUIRE_RESUME ses-nodeA-v1
SESSION_OUT ses-nodeA-v2
WRITE_FILE src/TransportP0.lean
import LojitaKernel.Kernel
import OrchE2E.TaskSpec
import OrchE2E.SolveP0

namespace OrchE2E.TransportP0
open LojitaKernel.Kernel OrchE2E.TaskSpec OrchE2E.SolveP0

def migrateP0ToV2 : SeqPro.{0} :=
  transportPro taskP0 taskP0V2 (fun f n => f n + 1)
    (fun _ _ => trivial)
    (fun f _ hf n => by dsimp only; rw [hf n])

end OrchE2E.TransportP0
EOF_FILE
EOF

OUT_B="$("$ORCH" wake --mode resume --backend mock \
  --dep LojitaKernel/Kernel.lean \
  --dep "$SANDBOX/TaskSpec.lean" \
  --dep "$SANDBOX/nodeA/src/SolveP0.lean" \
  "$SANDBOX/nodeA" P0_v2 "$SANDBOX/prompts/transport_p0.txt")"
echo "$OUT_B"
echo "$OUT_B" | grep -q "WON_SOLVED branch=wake mod=OrchE2E.TransportP0"
echo "$OUT_B" | grep -q "session=ses-nodeA-v2"

echo "=== [8] Ledger Inspection ==="
echo "--- root ledger ---"
"$ORCH" ledger-show "$SANDBOX/root"
echo "--- nodeA ledger ---"
"$ORCH" ledger-show "$SANDBOX/nodeA"

echo "=== ALL E2E MOCK SCENARIOS PASSED ==="
