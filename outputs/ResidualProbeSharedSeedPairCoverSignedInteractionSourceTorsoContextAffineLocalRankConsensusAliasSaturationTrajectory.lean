import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationUnitChecks

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 12500000
set_option maxRecDepth 53000

private theorem first_scope {b : Batch} (bound : (Closure.names b).all (fun n => Decidable.decide (n < 6)) = true)
    {n : Nat} (h : n ∈ Closure.names b) : n < 6 := of_decide_eq_true (List.all_eq_true.mp bound n h)

private def passes (base : CNF Nat) (r : Report) (a : Names) : Bool :=
  base.eval a.contains && r.2.2.contains (stamp r.1 a.contains)

theorem checked_bits {f : Bool → Bool} (all : [false,true].all f = true) (bit : Bool) :
    f bit = true :=
  List.all_eq_true.mp all bit (by cases bit <;> simp)

theorem checked_indices {n : Nat} {f : Fin n → Bool} (all : (List.finRange n).all f = true)
    (i : Fin n) : f i = true :=
  List.all_eq_true.mp all i (List.mem_finRange i)

private theorem start_words (released : Bool) (v : Fin 6) (bit : Bool) :
    ((sample released).2).all (fun r =>
      firstWords.any (fun a => passes exterior r a && (a.contains v.val == !bit))) = true := by
  have all : [false,true].all (fun tag => (List.finRange 6).all (fun v =>
      [false,true].all (fun bit => ((sample tag).2).all (fun r =>
        firstWords.any (fun a => passes exterior r a && (a.contains v.val == !bit)))))) = true := by
    decide +kernel
  exact checked_bits (checked_indices (checked_bits all released) v) bit

theorem quiet_at_start (released : Bool) : learn (sample released) = [] := by
  by_contra h
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
  have bound : (Closure.names (sample released)).all (fun v => Decidable.decide (v < 6)) = true := by
    cases released <;> decide +kernel
  let v : Fin 6 := ⟨l.1,first_scope bound (Closure.learned_names (root_ready released) hl)⟩
  have hits := start_words released v l.2
  have witness (r : Report) (used : r ∈ (sample released).2) :
      ∃ a : Names, exterior.eval a.contains = true ∧ stamp r.1 a.contains ∈ r.2.2 ∧ a.contains l.1 = !l.2 := by
    obtain ⟨a,_,ha⟩ := List.any_eq_true.mp (List.all_eq_true.mp hits r used)
    simp only [passes,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,v] at ha
    exact ⟨a,ha.1.1,ha.1.2,ha.2⟩
  have clash (sign : Bool) : sign ≠ !sign := by cases sign <;> simp
  rcases List.mem_append.mp hl with exteriorPin | localPin
  · obtain ⟨a,ha,_,opposite⟩ := witness pair (by simp [sample])
    have used : l ∈ learn (exterior,[]) := List.mem_append_left _ exteriorPin
    have model : Model (exterior,[]) a.contains := ⟨ha,by simp⟩
    exact clash l.2 ((learns_only_fixed model used).symm.trans opposite)
  · obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp localPin
    obtain ⟨a,ha,accepted,opposite⟩ := witness r hr
    have learned : l ∈ learn (exterior,[r]) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,by simp,used⟩)
    have model : Model (exterior,[r]) a.contains := ⟨ha,by simpa using accepted⟩
    exact clash l.2 ((learns_only_fixed model learned).symm.trans opposite)

theorem control_two_steps :
    learn (sample false) = [] ∧ next (sample false) = some (merged false) ∧
      learn (merged false) = [(5,true)] ∧ next (merged false) = some resolved := by
  have first : next (sample false) = some (merged false) := by
    simp [next_empty (quiet_at_start false),first_found,first_merge]
  have second : next (merged false) = some resolved := by rw [next_compact reawakened,next_resolves]
  exact ⟨quiet_at_start false,first,units_literal,second⟩

theorem released_phase_keeps_both_values :
    (∃ a, Model (merged true) a ∧ a 5 = false) ∧
      (∃ a, Model (merged true) a ∧ a 5 = true) := by
  exact ⟨⟨([0] : Names).contains,model_of_check (by decide +kernel),rfl⟩,
    ⟨([0,5] : Names).contains,model_of_check (by decide +kernel),rfl⟩⟩


end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

