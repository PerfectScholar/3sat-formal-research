import ResidualAffineObservationRankSharedRunNative

/-! Every unresolved answer has a reachable unresolved terminal residual. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1800000
set_option maxRecDepth 13000

private theorem known_collect (xs : List (Option Bool)) (known : ∀ x ∈ xs, x.isSome = true) :
    (GuardFactor.collect xs).isSome = true := by
  by_cases refuted : xs.any (· == some false) = true
  · simp [GuardFactor.collect,refuted]
  · have accepted : xs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro x used
      have got := known x used
      cases x with
      | none => simp at got
      | some b =>
        cases b
        · exact (refuted (List.any_eq_true.mpr ⟨_,used,rfl⟩)).elim
        · rfl
    simp [GuardFactor.collect,refuted,accepted]

private theorem known_somePhase (xs : List (Option Bool)) (known : ∀ x ∈ xs, x.isSome = true) :
    (Separator.somePhase xs).isSome = true := by
  by_cases accepted : xs.any (· == some true) = true
  · simp [Separator.somePhase,accepted]
  · have refuted : xs.all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro x used
      have got := known x used
      cases x with
      | none => simp at got
      | some b =>
        cases b
        · rfl
        · exact (accepted (List.any_eq_true.mpr ⟨_,used,rfl⟩)).elim
    simp [Separator.somePhase,accepted,refuted]

theorem evaluate_none_child {answer : Query → Option Bool} {ms : Menus}
    (hit : evaluate answer ms = none) :
    ∃ p ∈ keys ms, answer p = none := by
  by_contra! known
  have ready := known_somePhase (ms.map fun ps => GuardFactor.collect (ps.map answer)) (by
    intro x used
    obtain ⟨ps,hps,rfl⟩ := List.mem_map.mp used
    apply known_collect
    intro y listed
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
    have inKeys : p ∈ keys ms := List.mem_dedup.mpr (List.mem_flatten.mpr ⟨ps,hps,hp⟩)
    cases got : answer p with
    | none => exact (known p inKeys got).elim
    | some b => rfl)
  rw [evaluate_eq] at hit
  simp [hit] at ready

theorem solveFuel_none_terminal {k cap fuel : Nat} {root q : Query}
    (path : Reachable k root q) (enough : observationRank q ≤ fuel)
    (stall : solveFuel k cap fuel q = none) :
    ∃ p, Reachable k root p ∧ choose k p = none ∧ Conditioned.solve k cap p = none := by
  induction fuel generalizing q with
  | zero =>
    exact ⟨q,path,choose_none_of_rank_zero (Nat.eq_zero_of_le_zero enough),stall⟩
  | succ fuel ih =>
    cases first : Conditioned.solve k cap q with
    | some b => simp [solveFuel,first] at stall
    | none =>
      cases found : choose k q with
      | none => exact ⟨q,path,found,first⟩
      | some plan =>
        have out : evaluate (solveFuel k cap fuel) plan.2 = none := by
          simpa only [solveFuel,first,found,Option.orElse_none,Option.bind_some] using stall
        obtain ⟨child,used,later⟩ := evaluate_none_child out
        have decrease := chosen_child_rank_lt found used
        exact ih (.child path found used) (by omega) later

theorem solve_none_terminal {k cap : Nat} {q : Query} (stall : solve k cap q = none) :
    ∃ p, Reachable k q p ∧ choose k p = none ∧ Conditioned.solve k cap p = none :=
  solveFuel_none_terminal .initial (Nat.le_refl _) stall

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared