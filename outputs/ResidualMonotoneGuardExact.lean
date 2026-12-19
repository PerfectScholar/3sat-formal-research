import ResidualMonotoneGuardTable

namespace CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

open Cslib.Logic.PL

variable {I : Type} {aux : Finset Nat} {blocks : I → Finset Nat}

noncomputable def clause (g : Guard aux) (p : Finset Nat) : Clause Nat :=
  g.toList.map forget ++ p.toList.map (fun v => (v, true))

def Eligible (C : Choices I aux) (i : I) (g : Guard aux) : Prop :=
  admissible g ∧ g.card + (support C i g).card ≤ 3

def candidates (aux : Finset Nat) : Finset (Guard aux) :=
  ({1, 2, 3} : Finset Nat).biUnion fun n => (Finset.univ : Finset (↥aux × Bool)).powersetCard n

theorem mem_candidates (g : Guard aux) : g ∈ candidates aux ↔ 1 ≤ g.card ∧ g.card ≤ 3 := by
  simp only [candidates, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨n, hn, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  · intro h
    refine ⟨g.card, ?_, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

theorem candidates_card_le (aux : Finset Nat) : (candidates aux).card ≤
    ∑ n ∈ ({1, 2, 3} : Finset Nat), (2 * aux.card).choose n := by
  have count : (Finset.univ : Finset (↥aux × Bool)).card = 2 * aux.card := by
    simp [Fintype.card_prod, Nat.mul_comm]
  simpa only [candidates, Finset.card_powersetCard, count] using
    (Finset.card_biUnion_le (s := ({1, 2, 3} : Finset Nat))
      (t := fun n => (Finset.univ : Finset (↥aux × Bool)).powersetCard n))

noncomputable def formula [Fintype I] (C : Choices I aux) : CNF Nat := by
  classical
  exact (Finset.univ : Finset I).toList.flatMap fun i =>
    ((candidates aux).toList.filter (fun g => decide (Eligible C i g))).map fun g => clause g (support C i g)

theorem mem_formula [Fintype I] (C : Choices I aux) (r : Clause Nat) :
    r ∈ formula C ↔ ∃ i g, Eligible C i g ∧ clause g (support C i g) = r := by
  classical
  simp only [formula, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, g, ⟨_, eligible⟩, equal⟩
    exact ⟨i, g, eligible, equal⟩
  · rintro ⟨i, g, eligible, equal⟩
    have nonempty := Finset.card_pos.mpr eligible.1.1
    have cost := eligible.2
    exact ⟨i, g, ⟨(mem_candidates g).mpr (by omega), eligible⟩, equal⟩

theorem formula_width [Fintype I] (C : Choices I aux) : ∀ r ∈ formula C, r.length ≤ 3 := by
  intro r found
  obtain ⟨i, g, eligible, rfl⟩ := (mem_formula C r).mp found
  simpa [clause] using eligible.2

theorem formula_positive [Fintype I] (C : Choices I aux) : ExteriorPositive (formula C) aux := by
  intro r found l inRow outside
  obtain ⟨i, g, _, rfl⟩ := (mem_formula C r).mp found
  rcases List.mem_append.mp inRow with inner | outer
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp inner
    exact (outside p.1.property).elim
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp outer
    rfl

theorem formula_exact [Fintype I] (C : Choices I aux) (valid : Valid aux blocks C)
    (external : ∀ i, Disjoint (blocks i) aux) : RepresentsAll (formula C) aux blocks (fun _ => true) := by
  classical
  intro a
  rw [extensions_as_phases]
  constructor
  · rintro ⟨q, model⟩ i
    by_contra missing
    obtain ⟨g, good, activeNow, cost⟩ := valid.cuts i q
    have found := (mem_formula C (clause g (support C i g))).mpr ⟨i, g, ⟨good, cost⟩, rfl⟩
    obtain ⟨l, seen, on⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp model _ found)
    rcases List.mem_append.mp seen with inner | outer
    · obtain ⟨p, h, rfl⟩ := List.mem_map.mp inner
      exact activeNow p (Finset.mem_toList.mp h) (by simpa [forget, withPhase, p.1.property] using on)
    · obtain ⟨v, h, rfl⟩ := List.mem_map.mp outer
      have inBlock := support_scoped valid.inBlock i g (Finset.mem_toList.mp h)
      have outside : v ∉ aux := fun inside => Finset.disjoint_left.mp (external i) inBlock inside
      exact missing ⟨v, inBlock, by simpa [withPhase, outside] using on⟩
  · intro holds
    let p : Picks blocks := fun i => ⟨(holds i).choose, (holds i).choose_spec.1⟩
    have live (i : I) : a (p i).val = true := (holds i).choose_spec.2
    obtain ⟨q, yes⟩ := valid.cover p
    refine ⟨q, (CNF.eval_eq_true_iff _ _).mpr ?_⟩
    intro r found
    obtain ⟨i, g, _, rfl⟩ := (mem_formula C r).mp found
    apply (Clause.eval_eq_true_iff _ _).mpr
    by_cases off : active g q
    · have h : (p i).val ∈ support C i g := mem_support.mpr ⟨q, off, yes i⟩
      have outside : (p i).val ∉ aux := fun inside =>
        Finset.disjoint_left.mp (external i) (p i).property inside
      refine ⟨((p i).val, true), List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr h, rfl⟩), ?_⟩
      simpa [withPhase, outside] using live i
    · have witness : ∃ l ∈ g, q l.1 = l.2 := by
        unfold active at off
        push Not at off
        exact off
      obtain ⟨l, seen, on⟩ := witness
      refine ⟨forget l, List.mem_append_left _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr seen, rfl⟩), ?_⟩
      simpa [forget, withPhase, l.1.property] using on

theorem encoding_iff [Fintype I]
    (pairwise : Pairwise fun i j => Disjoint (blocks i) (blocks j))
    (large : ∀ i, 4 ≤ (blocks i).card) (external : ∀ i, Disjoint (blocks i) aux) :
    (∃ F, (∀ r ∈ F, r.length ≤ 3) ∧ ExteriorPositive F aux ∧ RepresentsAll F aux blocks (fun _ => true)) ↔
      ∃ C, Valid aux blocks C := by
  constructor
  · rintro ⟨F, width, positive, exact⟩
    exact ⟨_, table_of_encoding positive exact large width pairwise⟩
  · rintro ⟨C, valid⟩
    exact ⟨formula C, formula_width C, formula_positive C, formula_exact C valid external⟩

end CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable.encoding_iff
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.GuardTable.candidates_card_le
