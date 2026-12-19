import ResidualAffinePhaseMaskCollectiveDenialSolve
import ResidualAffinePhaseMaskDenialAntichainControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open Cofactor (Assignment)
open DenialAntichain.Controls (implied leftCover rightCover)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

def extra : Row := [(3,true),(4,true)]

def counted : Query := ([],[implied,leftCover,rightCover,extra])

theorem uncovered_by_individual : DenialAntichain.contract counted = counted := by decide +kernel

theorem collective_reduces : contract counted = ([],[leftCover,rightCover,extra]) := by decide +kernel

theorem counting_restored : AffineClauseVolume.BoundedOverlap.solve counted = none ∧
    AffineClauseVolume.BoundedOverlap.solve (contract counted) = some true :=
  ⟨by decide +kernel,by rw [collective_reduces]; decide +kernel⟩

theorem raw_decided : solveCNF counted.2 = some true := by decide +kernel

def aliases : Eqn := ⟨[3,4],true⟩

def withAliases (sign : Bool) : Query := ([aliases],[implied,leftCover,[(2,true),(4,sign)]])

theorem different_names_match : contract (withAliases true) = ([aliases],[leftCover,[(2,true),(4,true)]]) :=
  by decide +kernel

theorem flipped_misses : remove (SeedBinary.extend (withAliases false)) implied
    [leftCover,[(2,true),(4,false)]] = false := by decide +kernel

def positiveX : Row := [(1,true)]
def positiveY : Row := [(2,true)]
def negativeZ : Row := [(3,false)]
def negativeX : Row := [(1,false)]

def cycle : Query := ([⟨[1,2,3],false⟩],[positiveX,positiveY,negativeZ,negativeX])

def snapshot (q : Query) : Query :=
  let F := SeedBinary.extend q
  (q.1,(q.2.zipIdx).filterMap fun (r,i) =>
    if remove F r (q.2.take i ++ q.2.drop (i+1)) then none else some r)

theorem snapshot_drops_witnesses : snapshot cycle = (cycle.1,[negativeX]) := by decide +kernel

theorem sweep_keeps_witnesses : contract cycle = (cycle.1,[positiveY,negativeZ,negativeX]) := by decide +kernel

theorem cycle_unsatisfiable : ¬ AffineClauseVolume.Satisfiable cycle := by
  rintro ⟨a,_,yes⟩
  have pos := (CNF.eval_eq_true_iff ..).mp yes positiveX (by simp [cycle])
  have neg := (CNF.eval_eq_true_iff ..).mp yes negativeX (by simp [cycle])
  cases b : a 1 <;> simp [positiveX,negativeX,Clause.eval_cons,Clause.eval_nil,Literal.eval,b] at pos neg

theorem snapshot_unsafe : ¬ AffineClauseVolume.Satisfiable cycle ∧
    AffineClauseVolume.Satisfiable (snapshot cycle) := by
  refine ⟨cycle_unsatisfiable,?_⟩
  rw [snapshot_drops_witnesses]
  refine ⟨fun _ => false,?_⟩
  constructor
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    decide +kernel
  · decide +kernel

theorem sweep_preserves_unsatisfiability : ¬ AffineClauseVolume.Satisfiable (contract cycle) := by
  rintro ⟨a,model⟩
  exact cycle_unsatisfiable ⟨a,(contract_exact cycle a).mp model⟩

def gate : Row := [(4,true)]
def three : CNF Nat := [[(1,true)],[(2,true)],[(3,true)]]
def parityInput : Query := ([⟨[1,2,3,4],false⟩],gate::three)

theorem three_survive : contract parityInput = parityInput := by decide +kernel

theorem three_cover_gate (a : Assignment) (model : parityInput.1.Holds a)
    (yes : three.eval a = true) : gate.eval a = true := by
  have x := (CNF.eval_eq_true_iff ..).mp yes [(1,true)] (by decide)
  have y := (CNF.eval_eq_true_iff ..).mp yes [(2,true)] (by decide)
  have z := (CNF.eval_eq_true_iff ..).mp yes [(3,true)] (by decide)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at x y z
  have eq := model _ List.mem_cons_self
  cases b : a 4 <;> simp [gate,AffineEquation.Holds,Clause.eval_cons,Clause.eval_nil,Literal.eval,
    x,y,z,b,Bool.add_eq_xor] at eq ⊢

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial.Controls
