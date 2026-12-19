import ResidualTwoClauseBinaryBatch
import ResidualCoveredPivotLinear
import ResidualHornPairLinearFixtures

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences

open Cslib.Logic.PL DistinctSupports
open CanonicalResidual.PinSummary.ExteriorScope
open ImplicationCover (base check_model falsifiable_exact)
open BranchAgreement (Lit)

private theorem spare {r : Clause Nat} (rowSize : (support r).card = 3)
    {used : Finset Nat} (capacity : used.card ≤ 2) : (support r \ used).Nonempty := by
  apply Finset.card_pos.mp
  have split := Finset.card_sdiff_add_card_inter (support r) used
  have cap : (support r ∩ used).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans capacity
  omega

private theorem separate {r s : Clause Nat} (zr : (support r).card = 3) (zs : (support s).card = 3)
    (overlap : (support r ∩ support s).card ≤ 1) {used : Finset Nat} (cap : used.card ≤ 2) :
    ∃ x ∈ support r \ used, ∃ y ∈ support s \ used, x ≠ y := by
  classical
  by_contra no
  obtain ⟨x,hx⟩ := spare zr cap
  obtain ⟨y,hy⟩ := spare zs cap
  have equal {a b : Nat} (ha : a ∈ support r \ used) (hb : b ∈ support s \ used) :
      a = b := Classical.byContradiction fun neq => no ⟨a,ha,b,hb,neq⟩
  let allowed := insert x used
  have insideR : support r ⊆ allowed := by
    intro v hv
    by_cases present : v ∈ used
    · exact Finset.mem_insert_of_mem present
    · exact Finset.mem_insert.mpr (.inl ((equal (Finset.mem_sdiff.mpr ⟨hv,present⟩) hy).trans (equal hx hy).symm))
  have insideS : support s ⊆ allowed := by
    intro v hv
    by_cases present : v ∈ used
    · exact Finset.mem_insert_of_mem present
    · exact Finset.mem_insert.mpr (.inl (equal hx (Finset.mem_sdiff.mpr ⟨hv,present⟩)).symm)
  have maxSize : allowed.card ≤ 3 := (Finset.card_insert_le x used).trans (by omega)
  have commonR := Finset.eq_of_subset_of_card_le insideR (by omega)
  have commonS := Finset.eq_of_subset_of_card_le insideS (by omega)
  rw [← commonR.trans commonS.symm,Finset.inter_self,zr] at overlap
  omega

theorem linear_pair_extends {f : CNF Nat} (shape : HornPair.LinearThree f) {r s pins : Clause Nat}
    (left : r ∈ f) (right : s ∈ f) (size : pins.length ≤ 2)
    {a : Nat → Bool} (seed : ∀ l ∈ pins,a l.1 = l.2) :
    ∃ b, r.eval b = true ∧ s.eval b = true ∧ ∀ l ∈ pins,b l.1 = l.2 := by
  classical
  let used := (pins.map Prod.fst).toFinset
  have cap : used.card ≤ 2 := (List.toFinset_card_le _).trans (by simpa using size)
  have registered {l : Lit} (hl : l ∈ pins) : l.1 ∈ used :=
    List.mem_toFinset.mpr (List.mem_map_of_mem hl)
  by_cases same : r = s
  · subst s
    obtain ⟨v,hv⟩ := spare (shape.1 r left).2 cap
    obtain ⟨l,hl,rfl⟩ := support_mem.mp (Finset.mem_sdiff.mp hv).1
    let b := Function.update a l.1 l.2
    have paid : r.eval b = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [b]⟩
    refine ⟨b,paid,paid,fun q hq => ?_⟩
    have off : q.1 ≠ l.1 := fun eq => (Finset.mem_sdiff.mp hv).2 (eq ▸ registered hq)
    simpa [b,off] using seed q hq
  · obtain ⟨x,hx,y,hy,different⟩ :=
      separate (shape.1 r left).2 (shape.1 s right).2 (shape.2 r left s right same) cap
    obtain ⟨l,hl,rfl⟩ := support_mem.mp (Finset.mem_sdiff.mp hx).1
    obtain ⟨m,hm,rfl⟩ := support_mem.mp (Finset.mem_sdiff.mp hy).1
    let b := Function.update (Function.update a l.1 l.2) m.1 m.2
    refine ⟨b,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [b,different]⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,by simp [b]⟩,fun q hq => ?_⟩
    have offL : q.1 ≠ l.1 := fun eq => (Finset.mem_sdiff.mp hx).2 (eq ▸ registered hq)
    have offM : q.1 ≠ m.1 := fun eq => (Finset.mem_sdiff.mp hy).2 (eq ▸ registered hq)
    simpa [b,offL,offM] using seed q hq

private theorem linear_base {f : CNF Nat} (shape : HornPair.LinearThree f) : base f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  simp [(shape.1 r hr).1]

theorem linear_learned_empty {f : CNF Nat} (shape : HornPair.LinearThree f) : learned f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨listed,⟨a,_,denied⟩,r,hr,s,hs,law⟩ := (learned_exact f q).mp hq
  have small := (candidates_exact.mp listed).1
  have pinsSmall : (denial q).length ≤ 2 := by simpa [denial] using small
  obtain ⟨b,validR,validS,values⟩ := linear_pair_extends shape
    (List.mem_filter.mp hr).1 (List.mem_filter.mp hs).1 pinsSmall ((denial_exact a q).mpr denied)
  have model : (full (base f,r,s)).eval b = true := by
    simp [full,linear_base shape,CNF.eval_cons,CNF.eval_nil,validR,validS]
  have yes := law b model
  exact Bool.noConfusion (((denial_exact b q).mp values).symm.trans yes)

private theorem empty_precedes_equal {l m : Lit}
    (h : GuardAnchorOrder.Precedes ([] : CNF Nat) l m) : l = m := by
  let a (v : Nat) := if v = l.1 then l.2 else !m.2
  have holds : l.eval a = true := (Literal.eval_eq_true_iff ..).mpr (by simp [a])
  have right := (Literal.eval_eq_true_iff ..).mp (h a rfl holds)
  by_cases same : m.1 = l.1
  · exact Prod.ext same.symm (by simpa [a,same] using right)
  · change (if m.1 = l.1 then l.2 else !m.2) = m.2 at right
    rw [ite_eq_right same] at right
    cases h : m.2 <;> simp [h] at right

private theorem empty_minimum {r : Clause Nat} (distinct : r.Nodup) :
    ClauseMinimum.minimum (GuardImplicationTable.build []) r = r := by
  rw [ClauseMinimum.minimum,List.dedup_eq_self.mpr distinct]
  apply List.filter_eq_self.mpr
  intro l _
  have yes : ClauseMinimum.live (GuardImplicationTable.build []) l = true :=
    (check_model (by simp) [l]).mpr ⟨fun _ => l.2,rfl,fun p hp => by rw [List.mem_singleton.mp hp]⟩
  refine Bool.and_eq_true_iff.mpr ⟨yes,?_⟩
  have none : r.any (ClauseMinimum.better (GuardImplicationTable.build []) l) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro seen
    obtain ⟨m,hm,check⟩ := List.any_eq_true.mp seen
    obtain ⟨edge,rest⟩ := Bool.and_eq_true_iff.mp check
    have same := empty_precedes_equal ((GuardImplicationTable.precedes_exact (by simp) l m).mp edge)
    subst m
    rw [edge] at rest
    simp at rest
  simp [none]

private theorem empty_falsifiable {r : Clause Nat} (shape : r.IsExactThreeDistinct) :
    ImplicationCover.falsifiable (GuardImplicationTable.build []) r = true := by
  obtain ⟨l,m,n,rfl,d1,d2,d3⟩ := Clause.isExactThreeDistinct_iff.mp shape
  let a (v : Nat) : Bool := if v = l.1 then !l.2 else if v = m.1 then !m.2 else !n.2
  have lno : a l.1 = !l.2 := by simp [a]
  have mno : a m.1 = !m.2 := by simp [a,d1.symm]
  have nno : a n.1 = !n.2 := by simp [a,d2.symm,d3.symm]
  exact (falsifiable_exact (by simp) _).mpr ⟨a,rfl,by
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,lno,mno,nno]⟩

theorem linear_stage_fixed {f : CNF Nat} (shape : HornPair.LinearThree f) :
    ClauseMinimum.stage f = f := by
  unfold ClauseMinimum.stage
  split
  · rfl
  · rw [linear_base shape,ClauseMinimum.scan]
    calc
      _ = f.filterMap some := List.filterMap_congr (fun r hr => by
        have exactThree := CoveredPivot.Linear.exact_three shape r hr
        have size := (shape.1 r hr).1
        rw [ClauseMinimum.reduceRow,ite_eq_right (by omega),ite_eq_left (empty_falsifiable exactThree),
          empty_minimum (exactThree.2.of_map _)])
      _ = f := by simp

theorem linear_resolve_declines {f : CNF Nat} (shape : HornPair.LinearThree f)
    (nonempty : f ≠ []) : resolve f = none := by
  have stable : ClauseMinimum.normalize f = f := by
    rw [ClauseMinimum.normalize_iterate,Function.iterate_fixed (linear_stage_fixed shape)]
  have notBinary : ClauseMinimum.narrow f = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have width := (ClauseMinimum.narrow_exact f).mp yes r used
    have three := (shape.1 r used).1
    omega
  have same : align f = f := by simp [align,enrich,stable,notBinary,linear_learned_empty shape]
  simp [resolve,ClauseMinimum.resolve,same,stable,notBinary]

theorem unsatisfiable_linear_control :
    ¬ HornPair.exampleUnsat.Satisfiable ∧ learned HornPair.exampleUnsat = [] ∧
      resolve HornPair.exampleUnsat = none :=
  ⟨HornPair.example_unsat,linear_learned_empty HornPair.example_linear,
    linear_resolve_declines HornPair.example_linear (by decide +kernel)⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences
