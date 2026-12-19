import ResidualBinaryRepairLower
import Mathlib.Data.Fintype.Prod

namespace CanonicalResidual.ProjectionWidth.DisjointTails

open Cslib.Logic.PL

def Holds {I : Type} (tails : I → Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ i, ∃ v ∈ tails i, a v = true

def reject (xs : Finset Nat) (v : Nat) : Bool := decide (v ∉ xs)

private theorem repaired {I : Type} {tails : I → Finset Nat}
    (live : ∀ i, (tails i).Nonempty)
    (apart : ∀ i j, i ≠ j → Disjoint (tails i) (tails j))
    {i : I} {v : Nat} (seen : v ∈ tails i) {other : Finset Nat} (outside : ∀ j, Disjoint (tails j) other) :
    Holds tails (Function.update (reject (tails i ∪ other)) v true) := by
  classical
  intro j
  by_cases same : j = i
  · subst j
    exact ⟨v,seen,Function.update_self ..⟩
  · obtain ⟨w,hw⟩ := live j
    have notFirst : w ∉ tails i := fun inside => Finset.disjoint_left.mp (apart j i same) hw inside
    have notOther : w ∉ other := fun inside => Finset.disjoint_left.mp (outside j) hw inside
    have off : w ≠ v := fun equal => notFirst (equal ▸ seen)
    exact ⟨w,hw,by simp [Function.update_of_ne off,reject,notFirst,notOther]⟩

private theorem misses_side {I : Type} (tails : I → Finset Nat) (i : I) (other : Finset Nat) :
    ¬ Holds tails (reject (tails i ∪ other)) := by
  intro holds
  obtain ⟨v,hv,yes⟩ := holds i
  simp [reject,Finset.mem_union,hv] at yes

theorem reject_misses {I J : Type} (left : I → Finset Nat) (right : J → Finset Nat) (i : I) (j : J) :
    ¬ (Holds left (reject (left i ∪ right j)) ∨ Holds right (reject (left i ∪ right j))) := by
  rintro (first | second)
  · exact misses_side left i (right j) first
  · rw [Finset.union_comm] at second
    exact misses_side right j (left i) second

theorem reject_repaired {I J : Type} {left : I → Finset Nat} {right : J → Finset Nat}
    (leftLive : ∀ i, (left i).Nonempty) (rightLive : ∀ j, (right j).Nonempty)
    (leftApart : ∀ i i', i ≠ i' → Disjoint (left i) (left i'))
    (rightApart : ∀ j j', j ≠ j' → Disjoint (right j) (right j'))
    (cross : ∀ i j, Disjoint (left i) (right j)) {i : I} {j : J} {v : Nat}
    (seen : v ∈ left i ∪ right j) :
    Holds left (Function.update (reject (left i ∪ right j)) v true) ∨
      Holds right (Function.update (reject (left i ∪ right j)) v true) := by
  rcases Finset.mem_union.mp seen with first | second
  · exact Or.inl (repaired leftLive leftApart first (fun i' => cross i' j))
  · apply Or.inr
    rw [Finset.union_comm]
    exact repaired rightLive rightApart second (fun j' => (cross i j').symm)

/-- Every selected pair of disjoint tails forces its own clause, containing their whole union. -/
theorem count_and_width_lower {I J : Type} [Fintype I] [Fintype J]
    (left : I → Finset Nat) (right : J → Finset Nat) (g : CNF Nat)
    (leftLive : ∀ i, (left i).Nonempty) (rightLive : ∀ j, (right j).Nonempty)
    (leftApart : ∀ i i', i ≠ i' → Disjoint (left i) (left i'))
    (rightApart : ∀ j j', j ≠ j' → Disjoint (right j) (right j'))
    (cross : ∀ i j, Disjoint (left i) (right j))
    (models : ∀ a : Nat → Bool, g.eval a = true ↔ Holds left a ∨ Holds right a) :
    Fintype.card I * Fintype.card J ≤ g.length ∧
      ∀ i j, ∃ r ∈ g, (left i).card + (right j).card ≤ r.length := by
  classical
  let missed (pair : I × J) := left pair.1 ∪ right pair.2
  have fails (pair : I × J) : g.eval (reject (missed pair)) ≠ true :=
    fun yes => reject_misses left right pair.1 pair.2 ((models _).mp yes)
  have witness (pair : I × J) : ∃ r ∈ g, r.eval (reject (missed pair)) = false := by
    have h := mt (CNF.eval_eq_true_iff (reject (missed pair)) g).mpr (fails pair)
    obtain ⟨r,hr⟩ := not_forall.mp h
    exact ⟨r,(not_imp.mp hr).1,Bool.eq_false_iff.mpr (not_imp.mp hr).2⟩
  let pick (pair : I × J) := (witness pair).choose
  have picked (pair : I × J) : pick pair ∈ g ∧ (pick pair).eval (reject (missed pair)) = false :=
    (witness pair).choose_spec
  have carries (pair : I × J) (v : Nat) (seen : v ∈ missed pair) : (v,true) ∈ pick pair := by
    have good : g.eval (Function.update (reject (missed pair)) v true) = true :=
      (models _).mpr (reject_repaired leftLive rightLive leftApart rightApart cross seen)
    have forced := BinaryBasis.required_literal (picked pair).2
      ((CNF.eval_eq_true_iff ..).mp good _ (picked pair).1) (fun w different => Function.update_of_ne different ..)
    simpa [reject,seen] using forced
  have forcesUnion (p q : I × J) (same : pick p = pick q) : missed p ⊆ missed q := by
    intro v hv
    by_contra outside
    have sign : (v,true) ∈ pick q := same ▸ carries p v hv
    have model : (pick q).eval (reject (missed q)) = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),sign,by simp [reject,outside]⟩
    exact Bool.false_ne_true ((picked q).2.symm.trans model)
  have distinct : Function.Injective pick := by
    intro p q same
    have subset := forcesUnion p q same
    apply Prod.ext
    · by_contra differs
      obtain ⟨v,hv⟩ := leftLive p.1
      rcases Finset.mem_union.mp (subset (Finset.mem_union_left _ hv)) with first | second
      · exact Finset.disjoint_left.mp (leftApart _ _ differs) hv first
      · exact Finset.disjoint_left.mp (cross p.1 q.2) hv second
    · by_contra differs
      obtain ⟨v,hv⟩ := rightLive p.2
      rcases Finset.mem_union.mp (subset (Finset.mem_union_right _ hv)) with first | second
      · exact Finset.disjoint_left.mp (cross q.1 p.2) first hv
      · exact Finset.disjoint_left.mp (rightApart _ _ differs) hv second
  constructor
  · have maps : Set.MapsTo pick (↑(Finset.univ : Finset (I × J))) ↑g.toFinset :=
      fun pair _ => List.mem_toFinset.mpr (picked pair).1
    have lower := (Finset.card_le_card_of_injOn pick maps distinct.injOn).trans (List.toFinset_card_le g)
    simpa using lower
  · intro i j
    let pair := (i,j)
    have included : missed pair ⊆ ((pick pair).map Prod.fst).toFinset := fun v hv =>
      List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) (carries pair v hv))
    have lower := (Finset.card_le_card included).trans (List.toFinset_card_le ((pick pair).map Prod.fst))
    change (left i ∪ right j).card ≤ ((pick pair).map Prod.fst).length at lower
    rw [Finset.card_union_of_disjoint (cross i j),List.length_map] at lower
    exact ⟨pick pair,(picked pair).1,lower⟩

noncomputable def guardedSide {I : Type} [Fintype I] (z : Nat) (sign : Bool) (tails : I → Finset Nat) : CNF Nat :=
  Finset.univ.toList.map fun i => (z,sign) :: (tails i).toList.map (·,true)

noncomputable def guarded {I J : Type} [Fintype I] [Fintype J] (z : Nat)
    (left : I → Finset Nat) (right : J → Finset Nat) : CNF Nat :=
  guardedSide z true left ++ guardedSide z false right

theorem guarded_count {I J : Type} [Fintype I] [Fintype J] (z : Nat)
    (left : I → Finset Nat) (right : J → Finset Nat) :
    (guarded z left right).length = Fintype.card I + Fintype.card J := by
  simp [guarded,guardedSide]

theorem guarded_width {I J : Type} [Fintype I] [Fintype J] (z : Nat)
    (left : I → Finset Nat) (right : J → Finset Nat)
    (smallL : ∀ i, (left i).card ≤ 2) (smallR : ∀ j, (right j).card ≤ 2) :
    ∀ c ∈ guarded z left right, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with inLeft | inRight
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inLeft
    simpa using Nat.succ_le_succ (smallL i)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp inRight
    simpa using Nat.succ_le_succ (smallR j)

private theorem guardedSide_eval {I : Type} [Fintype I] (z : Nat) (sign : Bool) (tails : I → Finset Nat)
    (outside : ∀ i, z ∉ tails i) (a : Nat → Bool) (b : Bool) :
    (guardedSide z sign tails).eval (Function.update a z b) = true ↔ b = sign ∨ Holds tails a := by
  have evalTail (i : I) : Clause.eval (Function.update a z b) ((tails i).toList.map fun v => (v,true)) = true ↔
      ∃ v ∈ tails i, a v = true := by
    constructor
    · intro h
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
      have member := Finset.mem_toList.mp hv
      have off : v ≠ z := fun eq => outside i (eq ▸ member)
      exact ⟨v,member,by simpa only [Function.update_of_ne off] using value⟩
    · rintro ⟨v,hv,value⟩
      have off : v ≠ z := fun eq => outside i (eq ▸ hv)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),List.mem_map.mpr ⟨v,Finset.mem_toList.mpr hv,rfl⟩,
        by simpa only [Function.update_of_ne off] using value⟩
  rw [guardedSide,CNF.eval_map_eq_true_iff]
  simp only [Finset.mem_toList,Finset.mem_univ,Clause.eval_cons,Bool.or_eq_true,Literal.eval,
    Function.update_self,beq_iff_eq,evalTail,Holds]
  by_cases h : b = sign <;> simp [h]

theorem guarded_exact {I J : Type} [Fintype I] [Fintype J] (z : Nat)
    (left : I → Finset Nat) (right : J → Finset Nat) (freshL : ∀ i, z ∉ left i) (freshR : ∀ j, z ∉ right j)
    (a : Nat → Bool) :
    (∃ bit : Bool, (guarded z left right).eval (Function.update a z bit) = true) ↔ Holds left a ∨ Holds right a := by
  simp only [guarded,CNF.eval_append,Bool.and_eq_true,guardedSide_eval z true left freshL,
    guardedSide_eval z false right freshR,Bool.exists_bool]
  simp

theorem guarded_elimination_lower {I J : Type} [Fintype I] [Fintype J] (z : Nat)
    (left : I → Finset Nat) (right : J → Finset Nat) (g : CNF Nat)
    (freshL : ∀ i, z ∉ left i) (freshR : ∀ j, z ∉ right j)
    (leftLive : ∀ i, (left i).Nonempty) (rightLive : ∀ j, (right j).Nonempty)
    (leftApart : ∀ i i', i ≠ i' → Disjoint (left i) (left i'))
    (rightApart : ∀ j j', j ≠ j' → Disjoint (right j) (right j'))
    (cross : ∀ i j, Disjoint (left i) (right j))
    (exact : ∀ a : Nat → Bool, g.eval a = true ↔
      ∃ bit : Bool, (guarded z left right).eval (Function.update a z bit) = true) :
    Fintype.card I * Fintype.card J ≤ g.length ∧
      ∀ i j, ∃ r ∈ g, (left i).card + (right j).card ≤ r.length :=
  count_and_width_lower left right g leftLive rightLive leftApart rightApart cross
    (fun a => (exact a).trans (guarded_exact z left right freshL freshR a))

end CanonicalResidual.ProjectionWidth.DisjointTails

#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.count_and_width_lower
#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.guarded_elimination_lower
