import ResidualOppositeBinarySettleBasisNative
import ResidualLinearTwoPinRingControls

namespace CanonicalResidual.OppositeBinaryBalance.SettleBasis

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open ConditionalPartitionParity.Transversal.Range
open ConditionalPartitionParity.Transversal.Range.TwoPin (encoded encoded_sat)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

/-- Changing the last sign duplicates one row and removes exactly one forbidden word. -/
def sourceControl (flip : Bool) : CNF Nat :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
    [false,true].map fun z => [(0,x),(1,y),(2,z ^^ (flip && x && y && z))]

theorem paired_source_supports : (sourceControl false).map (List.map Prod.fst) =
    (sourceControl true).map (List.map Prod.fst) := rfl

private theorem source_valid (flip : Bool) : (sourceControl flip).IsExactThreeDistinct := by
  cases flip <;> decide +kernel

theorem paired_source_answer (flip : Bool) : (sourceControl flip).Satisfiable ↔ flip = true := by
  cases flip
  · constructor
    · rintro ⟨a,good⟩
      have has (x y z : Bool) : [(0,x),(1,y),(2,z)] ∈ sourceControl false := by
        cases x <;> cases y <;> cases z <;> decide +kernel
      have bad := (CNF.eval_eq_true_iff ..).mp good _ (has (!a 0) (!a 1) (!a 2))
      cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
        simp [Clause.eval_cons,Literal.eval,h0,h1,h2] at bad
    · intro no
      cases no
  · exact ⟨fun _ => rfl,fun _ => ⟨fun _ => false,by decide +kernel⟩⟩

theorem paired_encoded_answer (flip : Bool) : (encoded (sourceControl flip)).Satisfiable ↔
    flip = true :=
  (encoded_sat (source_valid flip)).trans (paired_source_answer flip)

def activeProbe (flip : Bool) : Query :=
  pairSlice (phaseInput (encoded (sourceControl flip)) false) (5,8) true true

/-- Raw replay of the two-control branch in the three-copy construction. -/
def activeProbeSummary (flip : Bool) : Bool × XORSAT.System × Bool :=
  let n := normalized (activeProbe flip)
  (XORSAT.solve n.1,newRows n,
    phaseImpossible (phaseInput (encoded (sourceControl flip)) false) (5,8) true true)

#eval (activeProbeSummary false,activeProbeSummary true)

def smallControl (flip : Bool) : CNF Nat :=
  (sourceControl flip).relabel (· + 2) ++
    [[(0,true),(5,true),(6,true)],[(1,true),(7,true),(8,true)]]

theorem small_control_answer (flip : Bool) : (smallControl flip).Satisfiable ↔ flip = true := by
  constructor
  · rintro ⟨a,model⟩
    have combined := (Bool.and_eq_true_iff.mp (by simpa only [smallControl,CNF.eval_append] using model)).1
    exact (paired_source_answer flip).mp ⟨a ∘ (· + 2),by simpa only [CNF.eval_relabel] using combined⟩
  · rintro rfl
    exact ⟨fun n => (n == 5) || (n == 7),by decide +kernel⟩

theorem small_control_common_probe (flip : Bool) :
    phaseImpossible ([],smallControl flip) (0,1) false false = false ∧
      (newRows (normalized (pairSlice ([],smallControl flip) (0,1) false false))).isEmpty = true := by
  cases flip <;> decide +kernel

private def ringProbe (flip : Bool) : Query :=
  pairSlice ([],CanonicalResidual.LinearTwoPinMinimum.Ring.Controls.fixture flip) (0,1) false false

theorem ring_probe_needs_binary_feedback (flip : Bool) :
    XORSAT.solve (normalized (ringProbe flip)).1 = true ∧
      (newRows (normalized (ringProbe flip))).isEmpty = false ∧
      phaseImpossible ([],CanonicalResidual.LinearTwoPinMinimum.Ring.Controls.fixture flip) (0,1) false false = !flip := by
  cases flip <;> decide +kernel

def twoWay : Query := ([],[[(0,false),(1,true)],[(1,false),(0,true)]])

theorem genuine_binary_feedback :
    (normalized twoWay).1 = [] ∧ (newRows (normalized twoWay)).isEmpty = false := by
  decide +kernel

end CanonicalResidual.OppositeBinaryBalance.SettleBasis
