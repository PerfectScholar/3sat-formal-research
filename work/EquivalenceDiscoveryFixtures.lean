import SignedSubstitutionIteration
import JointPropagationRepair
import PolarityRejectionParityCNF

/-! Two closures eliminate a consensus block, while exact ternary parity can hide equality. -/
namespace EquivalenceDiscoveryFixtures

open Cslib.Logic.PL Finset ForwardKnowledge PropagationRepair
open SignedPropagationSubstitution
open PolarityProjection (xorRows xorRows_exact)

private theorem consensus_output (n : Nat) (i : Fin n) (b : Bool) :
    (some i, b) ∈ close (compile (ConsensusRepair.formula n)) {(none, b)} := by
  let base : Finset (Literal (ConsensusRepair.Var n)) :=
    close (compile (ConsensusRepair.formula n)) {(none, b)}
  have fixed : Closed (compile (ConsensusRepair.formula n)) base := close_closed _ _
  have seed : (none, b) ∈ base := close_contains _ _ (mem_singleton_self _)
  let c : Clause (ConsensusRepair.Var n) := [(none, !b), (some i, b)]
  have inside : c ∈ ConsensusRepair.formula n :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by cases b <;> simp [c]⟩
  have slot := original_rule (ConsensusRepair.formula n) c (some i, b) inside (by simp [c])
  have shape : (rule c (some i, b)).body = {(none, b)} := by simp [rule, c, opposite]
  have premises : (rule c (some i, b)).body ⊆ base := by rw [shape]; exact singleton_subset_iff.mpr seed
  exact derives_of_closed fixed slot premises

theorem consensus_identified (n : Nat) (i : Fin n) :
    offset (probe (compile (ConsensusRepair.formula n)) none) (some i) = some false := by
  have low := consensus_output n i false
  have high := consensus_output n i true
  simp [offset, probe, low, high]

theorem consensus_batch_empty (n : Nat) :
    rewrite (mapping (probe (compile (ConsensusRepair.formula n)) none))
      (ConsensusRepair.formula n) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c membership
  obtain ⟨source, present, rfl⟩ := List.mem_map.mp (List.mem_filter.mp membership).1
  obtain ⟨i, _, kind⟩ := List.mem_flatMap.mp present
  let p := probe (compile (ConsensusRepair.formula n)) (none : ConsensusRepair.Var n)
  have atHub : mapping p none = (none, false) := by
    have pivot : p.pivot = none := rfl
    have h : offset p none = none := pivot ▸ offset_pivot p
    simp [mapping, h]
  have atLeaf : mapping p (some i) = (none, false) := by
    have h : offset p (some i) = some false := consensus_identified n i
    simp [mapping, h, show p.pivot = none from rfl]
  have nontrivial := (List.mem_filter.mp membership).2
  change (!tautology (source.map (rename (mapping p)))) = true at nontrivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at kind
  rcases kind with rfl | rfl <;>
    simp [rename, atHub, atLeaf, signedValue, tautology, opposite] at nontrivial

abbrev V (n : Nat) := Bool ⊕ Fin (n + 1)

def parallel (n : Nat) : CNF (V n) :=
  (List.finRange (n + 1)).flatMap fun i => xorRows (.inl false) (.inl true) (.inr i)

theorem parallel_models (n : Nat) (a : V n → Bool) :
    (parallel n).eval a = true ↔
      ∀ i : Fin (n + 1), a (.inr i) = Bool.xor (a (.inl false)) (a (.inl true)) := by
  simp [parallel, CNF.eval_flatMap_eq_true_iff, xorRows_exact]

theorem outputs_equal (n : Nat) (i j : Fin (n + 1)) (a : V n → Bool)
    (model : (parallel n).eval a = true) : a (.inr i) = a (.inr j) := by
  have all := (parallel_models n a).mp model
  exact (all i).trans (all j).symm

private theorem clause_shape {n : Nat} {c : Clause (V n)} (present : c ∈ parallel n) :
    ∃ i : Fin (n + 1), ∃ p q r : Bool, c = [(.inl false, p), (.inl true, q), (.inr i, r)] := by
  obtain ⟨i, _, membership⟩ := List.mem_flatMap.mp present
  simp only [xorRows, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl
  · exact ⟨i, true, true, false, rfl⟩
  · exact ⟨i, true, false, true, rfl⟩
  · exact ⟨i, false, true, true, rfl⟩
  · exact ⟨i, false, false, false, rfl⟩

theorem all_exact_three (n : Nat) (c : Clause (V n)) (present : c ∈ parallel n) :
    c.length = 3 ∧ (c.map Prod.fst).Nodup := by
  obtain ⟨i, p, q, r, rfl⟩ := clause_shape present
  simp

private theorem opposite_injective {W : Type} : Function.Injective (opposite (V := W)) := by
  intro a b eq
  simpa [opposite] using congrArg opposite eq

private theorem rule_body_of_nodup {W : Type} [DecidableEq W]
    (c : Clause W) (l : Literal W) (nodup : c.Nodup) (inC : l ∈ c) :
    (rule c l).body.card = c.length - 1 := by
  rw [rule, List.toFinset_card_of_nodup ((nodup.filter _).map opposite_injective),
    List.length_map, ← nodup.erase_eq_filter, List.length_erase_of_mem inC]

private theorem body_card {n : Nat} (r : Rule (Literal (V n))) (inRules : r ∈ compile (parallel n)) :
    r.body.card = 2 := by
  obtain ⟨c, present, hr⟩ := List.mem_flatMap.mp inRules
  obtain ⟨l, inC, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, p, q, s, eq⟩ := clause_shape present
  have nodup : c.Nodup := by simp [eq]
  have size : c.length = 3 := by simp [eq]
  rw [rule_body_of_nodup c l nodup inC, size]

theorem singleton_stalls (n : Nat) (l : Literal (V n)) :
    Closed (compile (parallel n)) {l} := by
  apply Subset.antisymm
  · intro a included
    rcases mem_step.mp included with assumed | ⟨r, hr, needed, _⟩
    · exact assumed
    · have count := card_le_card needed
      rw [body_card r hr, card_singleton] at count
      omega
  · exact seed_step _ _

private theorem close_fixed {W : Type} [DecidableEq W] (program : List (Rule W)) (seed : Finset W)
    (unchanged : Closed program seed) : close program seed = seed :=
  Subset.antisymm (close_least program unchanged Subset.rfl) (close_contains program seed)

theorem parallel_probe_stalls (n : Nat) :
    SignedSubstitutionIteration.pick (parallel n) = none := by
  apply (SignedSubstitutionIteration.pick_none _).mpr
  intro x _ v _
  have low : close (compile (parallel n)) {(x, false)} = {(x, false)} :=
    close_fixed _ _ (singleton_stalls n (x, false))
  have high : close (compile (parallel n)) {(x, true)} = {(x, true)} :=
    close_fixed _ _ (singleton_stalls n (x, true))
  by_cases same : v = x <;> simp [offset, probe, low, high, same]

private theorem opponent_in_body {W : Type} [DecidableEq W] (c : Clause W)
    (source target : Literal W) (present : source ∈ c) (different : source ≠ target) :
    opposite source ∈ (rule c target).body :=
  List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨source, List.mem_filter.mpr ⟨present, bne_iff_ne.mpr different⟩, rfl⟩)

private theorem rule_input {n : Nat} (r : Rule (Literal (V n))) (inRules : r ∈ compile (parallel n)) :
    ∃ b s : Bool, (.inl b, s) ∈ r.body := by
  obtain ⟨c, present, hr⟩ := List.mem_flatMap.mp inRules
  obtain ⟨l, inC, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, p, q, s, eq⟩ := clause_shape present
  by_cases left : l.1 = .inl false
  · have diff : ((.inl true, q) : Literal (V n)) ≠ l := by
      intro h
      have atLeft := congrArg Prod.fst h
      simp [left] at atLeft
    exact ⟨true, !q, opponent_in_body c (.inl true, q) l (by simp [eq]) diff⟩
  · have diff : ((.inl false, p) : Literal (V n)) ≠ l := fun h => left (congrArg Prod.fst h).symm
    exact ⟨false, !p, opponent_in_body c (.inl false, p) l (by simp [eq]) diff⟩

theorem output_assumptions_stall (n : Nat) (seed : Finset (Literal (V n)))
    (outside : ∀ a b : Bool, ((.inl a, b) : Literal (V n)) ∉ seed) :
    close (compile (parallel n)) seed = seed := by
  apply close_fixed
  apply Subset.antisymm
  · intro a added
    rcases mem_step.mp added with original | ⟨r, hr, needed, _⟩
    · exact original
    · obtain ⟨b, p, present⟩ := rule_input r hr
      exact (outside b p (needed present)).elim
  · exact seed_step _ _

theorem disagree_not_refuted (n : Nat) (i j : Fin (n + 1)) (different : i ≠ j) (b : Bool) :
    conflict (close (compile (parallel n)) {((.inr i : V n), b), (.inr j, !b)}) = false := by
  rw [output_assumptions_stall n _ (by simp)]
  simp [conflict, opposite, different, Ne.symm different]

def collapse (n : Nat) : Substitution (V n)
  | .inl b => (.inl b, false)
  | .inr _ => (.inr 0, false)

theorem collapse_fixed (n : Nat) (a : V n → Bool) (model : (parallel n).eval a = true) :
    restore (collapse n) a = a := by
  funext v
  cases v with
  | inl b => rfl
  | inr i => exact outputs_equal n 0 i a model

theorem one_gate (n : Nat) (a : V n → Bool) :
    (rewrite (collapse n) (parallel n)).eval a =
      (xorRows (.inl false) (.inl true) (.inr (0 : Fin (n + 1)))).eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [rewrite_eval, parallel_models, xorRows_exact]
  constructor
  · intro all
    exact all 0
  · intro single i
    exact single

end EquivalenceDiscoveryFixtures

#print axioms EquivalenceDiscoveryFixtures.consensus_batch_empty
#print axioms EquivalenceDiscoveryFixtures.parallel_probe_stalls
#print axioms EquivalenceDiscoveryFixtures.disagree_not_refuted
#print axioms EquivalenceDiscoveryFixtures.collapse_fixed
#print axioms EquivalenceDiscoveryFixtures.one_gate
