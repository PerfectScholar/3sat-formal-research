import ResidualPhaseChoiceTernaryDenialPairAbsorption
import ResidualPhaseChoiceTernaryDenialControls

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Controls

open BinaryAffine (Lit)
open Ternary (Entry)

set_option maxHeartbeats 5500000
set_option maxRecDepth 15500

private def bit (k : Nat) : Lit := (k,true)
private def atBit (i k : Nat) : Choice := (i,bit k)
private def row (i : Nat) : Domain := ([bit 0,bit 1],i)

def exampleState : State :=
  let ds := [0,1,2,3].map row
  let forbidden := [(atBit 0 0,atBit 3 1),(atBit 1 0,atBit 3 0)]
  let pool := options ds
  (ds,pool.flatMap fun a => (pool.filter fun b => MatchingPairFeedback.keep forbidden (a,b)).map (a,·))

private def triple : Entry := (atBit 0 0,atBit 1 0,atBit 2 0)
private def edge : Edge := (atBit 0 0,atBit 1 0)
private def border : MatchingPairFeedback.Boundary := (row 0,row 1)
private def plan : Plan := (exampleState.1,[triple])
private def init : Stage := (exampleState.2,[triple])
private def feedback := pairStage plan init

attribute [local irreducible] MatchingRefutationStore.sweep

private theorem initial_view : expanded plan init = exampleState := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem feedback_here : feedback = MatchingRefutationStore.sweep exampleState := by
  unfold feedback pairStage
  rw [initial_view]

theorem initially_viable : viable exampleState.2 [triple] = [triple] := by decide +kernel

private theorem unique : Unique exampleState := by
  change [0,1,2,3].Nodup
  decide +kernel

private theorem available_request :
    ∃ q, (edge,q) ∈ MatchingRefutationStore.requests exampleState ∧ (([],3) : Domain) ∈ q := by
  let rest := MatchingPairFeedback.exterior exampleState border
  have cut : border ∈ MatchingPairFeedback.boundaries exampleState := by decide +kernel
  have fits : edge ∈ MatchingPairFeedback.pairs exampleState.2 border := by decide +kernel
  have remains : row 3 ∈ rest.1 := by decide +kernel
  obtain ⟨ns,hn,seen⟩ := MatchingComponents.row_covered remains
  let region := MatchingComponents.piece rest ns
  have inRegion : row 3 ∈ region.1 := MatchingComponents.piece_mem.mpr ⟨remains,seen⟩
  have regionLive : region ∈ MatchingPairFeedback.pieces exampleState border := List.mem_map_of_mem hn
  let q := MatchingPairFeedback.query exampleState.2 region edge
  have trap : MatchingPairFeedback.restrictRow exampleState.2 edge (row 3) = ([],3) := by
    apply beq_iff_eq.mp
    decide +kernel
  refine ⟨q,List.mem_flatMap.mpr ⟨border,cut,List.mem_flatMap.mpr
    ⟨region,regionLive,List.mem_map_of_mem fits⟩⟩,?_⟩
  rw [← trap]
  exact List.mem_map_of_mem inRegion

private theorem pair_learned : edge ∉ feedback.1.2 := by
  obtain ⟨q,asked,empty⟩ := available_request
  have listed : q ∈ MatchingRefutationStore.catalogue (MatchingRefutationStore.requests exampleState) :=
    List.mem_dedup.mpr (List.mem_map_of_mem (f := Prod.snd) asked)
  have distinct := MatchingRefutationStore.request_catalogue_unique unique listed
  have noMatch := MatchingRelaxation.refutes_empty_row distinct empty rfl
  have answered : MatchingRefutationStore.trial exampleState.2 q = true := by
    simp [MatchingRefutationStore.trial,noMatch]
  rw [feedback_here]
  exact MatchingRefutationStore.sweep_drops_refuted_request asked answered

private theorem pair_missing : allowed feedback.1.2 (atBit 0 0) (atBit 1 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact pair_learned (List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp yes).1))

private theorem no_longer_viable :
    TripleExtension.internal feedback.1.2 triple = false := by
  have missing : allowed feedback.1.2 (0,bit 0) (1,bit 0) = false := pair_missing
  simp [TripleExtension.internal,triple,atBit,ChoiceHelly.coherent,missing]

theorem pair_refutation_skips_ternary_matching :
    Closure.queries feedback.1 [triple] = [query feedback.1 triple] ∧
      Closure.queries feedback.1 (viable feedback.1.2 [triple]) = [] ∧
      keepTriples feedback [triple] = [] := by
  have screened : viable feedback.1.2 [triple] = [] := by simp [viable,no_longer_viable]
  refine ⟨by simp [Closure.queries],by simp [screened,Closure.queries],?_⟩
  simp [keepTriples,screened,JointClosure.keepTriples]

private theorem projected_pair_missing :
    allowed (advance plan init).1 (atBit 0 0) (atBit 1 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro allowedNow
  have after : allowed feedback.1.2 (atBit 0 0) (atBit 1 0) = true :=
    (project_exact.mp allowedNow).2
  exact Bool.false_ne_true (pair_missing.symm.trans after)

theorem absorbed_triple_needs_no_witness_row :
    Closure.learned (problem plan (advance plan init)) (advance plan init).2 = [triple] ∧
      active plan (advance plan init) = [] ∧
      (expanded plan (advance plan init)).1.length = exampleState.1.length := by
  have removed : (advance plan init).2 = [] := pair_refutation_skips_ternary_matching.2.2
  have learned : Closure.learned (problem plan (advance plan init)) (advance plan init).2 = [triple] := by
    rw [removed]
    simp [Closure.learned,problem,plan]
  have screened : TripleExtension.internal (advance plan init).1 triple = false := by
    have missing : allowed (advance plan init).1 (0,bit 0) (1,bit 0) = false := projected_pair_missing
    simp [TripleExtension.internal,triple,atBit,ChoiceHelly.coherent,missing]
  have none : active plan (advance plan init) = [] := by simp [active,learned,viable,screened]
  refine ⟨learned,none,?_⟩
  unfold expanded
  rw [compiled_row_count,none]
  rfl

private def genuine : Entry := (atBit 0 0,atBit 1 0,atBit 2 0)

theorem genuine_ternary_survives_pair_screen :
    viable TernaryDenial.Controls.exampleState.2 [genuine] = [genuine] ∧
      deny (TernaryDenial.Controls.exampleState,[]) genuine = true := by
  exact ⟨by decide +kernel,TernaryDenial.Controls.simultaneous_extension_refuted⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.JointClosure.Absorption.Controls
