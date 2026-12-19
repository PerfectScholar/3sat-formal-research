import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSourceExplicit
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawTransport
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationTrajectory

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2500000
attribute [local irreducible] learn close Alias.find merge

def mid (released : Bool) : Batch := merge (SourceControl.concrete released) SourceControl.gateLink

private def words : List Names :=
  [[0],[0,3,6],[0,4,7],[0,5],[1,5],[2,5],[1,3,4,5,6,7]]

def releasedWords : List Names :=
  [[0],[0,3,4,6,7],[0,5],[1,5],[2,5]]

private def checksReport (base : CNF Nat) (r : Report) (a : Names) : Bool :=
  base.eval a.contains && r.2.2.contains (stamp r.1 a.contains)

theorem raw_concrete_collected (released : Bool) :
    collect 2 8 (decode (formula released)) = some (SourceControl.concrete released) :=
  (raw_collect_eq released).trans (SourceControl.concrete_collected released)

private theorem initial_ready (released : Bool) : Ready (SourceControl.concrete released) :=
  (collect_spec (SourceControl.concrete_collected released)).1

private theorem root_name_bound {released : Bool} {v : Nat}
    (live : v ∈ Closure.names (SourceControl.concrete released)) : v < 8 := by
  have checked : (Closure.names (SourceControl.concrete released)).all
      (fun n => Decidable.decide (n < 8)) = true := by
    cases released <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked v live)

private theorem first_scope_words (released : Bool) (v : Fin 8) (bit : Bool) :
    (SourceControl.concrete released).2.all (fun r => words.any (fun a =>
      checksReport SourceControl.exterior r a && (a.contains v.val == !bit))) = true := by
  have checked : [false,true].all (fun tag => (List.finRange 8).all (fun i =>
      [false,true].all (fun b => (SourceControl.concrete tag).2.all (fun r => words.any (fun a =>
        checksReport SourceControl.exterior r a && (a.contains i.val == !b)))))) = true := by
    decide +kernel
  exact checked_bits (checked_indices (checked_bits checked released) v) bit

private theorem opposite_in_report {released : Bool} {r : Report} (used : r ∈ (SourceControl.concrete released).2)
    {l : Literal Nat} (live : l.1 ∈ Closure.names (SourceControl.concrete released)) :
    ∃ a : Names, Model (SourceControl.exterior,[r]) a.contains ∧ a.contains l.1 = !l.2 := by
  let v : Fin 8 := ⟨l.1,root_name_bound live⟩
  obtain ⟨a,_,tests⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (first_scope_words released v l.2) r used)
  simp only [checksReport,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,v] at tests
  exact ⟨a,⟨tests.1.1,by simpa using tests.1.2⟩,tests.2⟩

private theorem clash (b : Bool) : b ≠ !b := by cases b <;> simp

theorem source_quiet (released : Bool) : learn (SourceControl.concrete released) = [] := by
  by_contra nonempty
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
  have live := Closure.learned_names (initial_ready released) hl
  unfold learn at hl
  rcases List.mem_append.mp hl with alone | inReport
  · let r := SourceControl.packet SourceControl.pairSite SourceControl.pairAccepts
    have used : r ∈ (SourceControl.concrete released).2 := List.mem_cons_self
    obtain ⟨a,model,opposite⟩ := opposite_in_report used live
    have found : l ∈ learn (SourceControl.exterior,[]) := by
      unfold learn
      exact List.mem_append_left _ alone
    have base : Model (SourceControl.exterior,[]) a.contains := ⟨model.1,by simp⟩
    exact clash l.2 ((learns_only_fixed base found).symm.trans opposite)
  · obtain ⟨r,used,present⟩ := List.mem_flatMap.mp inReport
    obtain ⟨a,model,opposite⟩ := opposite_in_report used live
    have found : l ∈ learn (SourceControl.exterior,[r]) := by
      unfold learn
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,by simp,present⟩)
    exact clash l.2 ((learns_only_fixed model found).symm.trans opposite)

theorem raw_first_move (released : Bool) :
    next (SourceControl.concrete released) = some (mid released) := by
  rw [next_empty (source_quiet released),raw_alias_found (raw_concrete_collected released)]
  rfl

theorem source_forces_after_alias :
    SourceControl.gateLiteral ∈ learn (mid false) := by
  obtain ⟨r,used,proved⟩ := raw_gate_unit (raw_concrete_collected false)
  have present : transform (SourceControl.concrete false).1 SourceControl.gateLink r ∈ (mid false).2 := by
    unfold mid merge
    exact List.mem_map_of_mem used
  unfold learn
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,present,proved⟩)

theorem raw_second_move :
    next (mid false) = some (compact (mid false)) :=
  next_compact (fun empty => List.not_mem_nil (empty ▸ source_forces_after_alias))

theorem released_root_word {a : Names} (listed : a ∈ releasedWords) :
    Model (SourceControl.concrete true) a.contains ∧ a.contains 4 = a.contains 3 := by
  have verified : releasedWords.all (fun w =>
      checks (SourceControl.concrete true) w && (w.contains 4 == w.contains 3)) = true := by
    decide +kernel
  have test := List.all_eq_true.mp verified _ listed
  exact ⟨model_of_check (Bool.and_eq_true_iff.mp test).1,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).2⟩

private theorem released_mid_word {a : Names} (listed : a ∈ releasedWords) :
    Model (mid true) a.contains := by
  obtain ⟨root,equal⟩ := released_root_word listed
  apply (merge_model (initial_ready true) (by decide) a.contains).mpr
  have restore : SignedPropagationSubstitution.restore (substitution SourceControl.gateLink) a.contains =
      a.contains := by
    funext v
    by_cases changed : v = 4
    · subst v
      exact equal.symm
    · simp [SignedPropagationSubstitution.restore,substitution,SourceControl.gateLink,
        SignedPropagationSubstitution.signedValue,changed]
  rwa [restore]

private theorem mid_bound {v : Nat} (live : v ∈ Closure.names (mid true)) : v < 8 := by
  have original : 3 ∈ Closure.names (SourceControl.concrete true) := by decide +kernel
  exact root_name_bound (merge_names_subset (p := SourceControl.gateLink) original live)

theorem released_mid_quiet : learn (mid true) = [] := by
  by_contra nonempty
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ nonempty
  have ready : Ready (mid true) := merge_ready (initial_ready true) (by decide)
  let v : Fin 8 := ⟨l.1,mid_bound (Closure.learned_names ready hl)⟩
  have all : (List.finRange 8).all (fun i => [false,true].all (fun b =>
      releasedWords.any (fun a => a.contains i.val == !b))) = true := by
    decide +kernel
  obtain ⟨a,listed,ha⟩ := List.any_eq_true.mp (checked_bits (checked_indices all v) l.2)
  have opposite : a.contains l.1 = !l.2 := beq_iff_eq.mp ha
  exact clash l.2 ((learns_only_fixed (released_mid_word listed) hl).symm.trans opposite)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
