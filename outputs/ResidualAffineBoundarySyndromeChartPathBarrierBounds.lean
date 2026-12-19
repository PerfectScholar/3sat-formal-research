import ResidualAffineBoundarySyndromeChartPathBarrier

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)

set_option maxHeartbeats 1450000

theorem sources_card {m : Nat} (hm : 3 ≤ m) : (sources m).card = m-2 := by
  have zero : 0 ∈ Finset.range (m-1) := Finset.mem_range.mpr (by omega)
  simp only [sources,Finset.card_erase_of_mem zero,Finset.card_range]
  omega

theorem affected_card_lower {m : Nat} {S : Finset Nat} (valid : S ⊆ sources m) (some : S.Nonempty) :
    S.card+2 ≤ (affected S).card := by
  let top := S.max' some
  have topIn : top ∈ S := Finset.max'_mem _ _
  have nextOut : top+1 ∉ S := by
    intro next
    have b : top+1 ≤ top := Finset.le_max' _ _ next
    omega
  have zeroOut : 0 ∉ S ∪ S.image (·+1) := by
    rw [Finset.mem_union]
    rintro (mem | img)
    · have := mem_sources.mp (valid mem)
      omega
    · obtain ⟨j,_,bad⟩ := Finset.mem_image.mp img
      omega
  have witness : insert (top+1) S ⊆ S ∪ S.image (·+1) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ topIn)
    · exact Finset.mem_union_left _ old
  have size := Finset.card_le_card witness
  rw [Finset.card_insert_of_notMem nextOut] at size
  rw [affected,Finset.card_insert_of_notMem zeroOut]
  omega

theorem affected_sufficient {m : Nat} {S : Finset Nat} (wide : 3 ≤ m) (valid : S ⊆ sources m) :
    Own (affected S) (Blocks m S) := by
  intro a b same
  have guard : a 0 = b 0 := same _ (Finset.mem_insert_self ..)
  have observed {i : Nat} (used : i ∈ S) : a i = b i :=
    same i (Finset.mem_insert_of_mem (Finset.mem_union_left _ used))
  have after {i : Nat} (used : i ∈ S) : a (i+1) = b (i+1) :=
    same _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ used)))
  have edge_reads (i : Nat) (used : i ∈ edges m S) :
      value m a i = value m b i ∧ value m a (i+1) = value m b (i+1) := by
    rcases Finset.mem_union.mp used with l | last
    · rcases Finset.mem_union.mp l with mid | first
      · have within := mem_sources.mp (valid mid)
        simp [value,show i ≠ 0 by omega,show i ≠ m by omega,show i+1 ≠ m by omega,observed mid,after mid]
      · by_cases yes : 1 ∈ S
        · have eq : i = 0 := by simpa [yes] using first
          subst i
          simp [value,show (1 : Nat) ≠ m by omega,observed yes]
        · simp [yes] at first
    · by_cases yes : m-2 ∈ S
      · have eq : i = m-1 := by simpa [yes] using last
        subst i
        have succ : m-1+1 = m := by omega
        have index : m-2+1 = m-1 := by omega
        have seen : a (m-1) = b (m-1) := index ▸ after yes
        simp [value,succ,show m-1 ≠ 0 by omega,show m-1 ≠ m by omega,seen]
      · simp [yes] at last
  simp only [Blocks,guard]
  refine and_congr_right fun _ => exists_congr fun i => and_congr_right fun hi => ?_
  obtain ⟨left,right⟩ := edge_reads i hi
  rw [Falls,Falls,left,right]

theorem exact_proper_support {m : Nat} {S ns : Finset Nat} (wide : 3 ≤ m) (valid : S ⊆ sources m)
    (proper : S ≠ sources m) (some : S.Nonempty) :
    Own ns (Blocks m S) ↔ affected S ⊆ ns := by
  constructor
  · intro reads v hv
    exact essential_mem (affected_essential wide valid proper some v hv) reads
  · intro has a b same
    exact affected_sufficient wide valid a b (fun v used => same v (has used))

theorem proper_width {m : Nat} {S ns : Finset Nat} (wide : 3 ≤ m) (valid : S ⊆ sources m)
    (proper : S ≠ sources m) (some : S.Nonempty) (cert : Own ns (Blocks m S)) :
    S.card + 2 ≤ ns.card :=
  (affected_card_lower valid some).trans (Finset.card_le_card
    ((exact_proper_support wide valid proper some).mp cert))

def joinPieces (parts : List (Finset Nat)) : Finset Nat := parts.foldr (· ∪ ·) ∅

theorem mem_joinPieces {parts : List (Finset Nat)} {i : Nat} :
    i ∈ joinPieces parts ↔ ∃ S ∈ parts, i ∈ S := by
  induction parts with
  | nil => simp [joinPieces]
  | cons s parts ih =>
    change i ∈ s ∪ joinPieces parts ↔ _
    rw [Finset.mem_union,ih]
    constructor
    · rintro (yes | ⟨t,used,yes⟩)
      · exact ⟨s,List.mem_cons_self,yes⟩
      · exact ⟨t,List.mem_cons_of_mem _ used,yes⟩
    · rintro ⟨t,used,yes⟩
      rcases List.mem_cons.mp used with rfl | later
      · exact Or.inl yes
      · exact Or.inr ⟨t,later,yes⟩

theorem joinPieces_card_bound (parts : List (Finset Nat)) (cap : Nat)
    (all : ∀ S ∈ parts, S.card ≤ cap) : (joinPieces parts).card ≤ parts.length * cap := by
  induction parts with
  | nil => simp [joinPieces]
  | cons s tail ih =>
    change (s ∪ joinPieces tail).card ≤ (tail.length+1)*cap
    rw [Nat.succ_mul]
    exact (Finset.card_union_le ..).trans (by
      have first := all s List.mem_cons_self
      have rest := ih fun t ht => all t (List.mem_cons_of_mem _ ht)
      omega)

inductive Build (m width arity : Nat) : Finset Nat → Prop
  | leaf (j : Nat) (used : j ∈ sources m) : Build m width arity {j}
  | fuse (parts : List (Finset Nat)) (names : Finset Nat)
      (children : ∀ S ∈ parts, Build m width arity S) (few : parts.length ≤ arity)
      (small : names.card ≤ width) (reads : Own names (Blocks m (joinPieces parts))) :
      Build m width arity (joinPieces parts)

theorem build_bound {m width arity : Nat} {S : Finset Nat} (wide : 3 ≤ m)
    (readable : 3 ≤ width) (positive : 1 ≤ arity) (large : arity * (width-2) < m-2)
    (made : Build m width arity S) : S ⊆ sources m ∧ S ≠ sources m ∧ S.card ≤ width-2 := by
  induction made with
  | leaf j mem =>
    have one : 1 ≤ width-2 := by omega
    have capacity : width-2 ≤ arity * (width-2) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (width-2) positive
    refine ⟨Finset.singleton_subset_iff.mpr mem,?_,by simpa using one⟩
    intro all
    have size : (sources m).card = 1 := by rw [← all,Finset.card_singleton]
    rw [sources_card wide] at size
    omega
  | fuse parts names children few small reads ih =>
    have valid : joinPieces parts ⊆ sources m := by
      intro j hj
      obtain ⟨part,inList,inPart⟩ := mem_joinPieces.mp hj
      exact (ih part inList).1 inPart
    have bound : (joinPieces parts).card ≤ arity*(width-2) :=
      (joinPieces_card_bound parts (width-2) fun t ht => (ih t ht).2.2).trans (Nat.mul_le_mul_right _ few)
    have proper : joinPieces parts ≠ sources m := by
      intro eq
      rw [eq,sources_card wide] at bound
      omega
    refine ⟨valid,proper,?_⟩
    by_cases nonempty : (joinPieces parts).Nonempty
    · have lower := proper_width wide valid proper nonempty reads
      omega
    · have gone := Finset.not_nonempty_iff_eq_empty.mp nonempty
      simp [gone]

theorem full_unbuildable {m width arity : Nat} (wide : 3 ≤ m) (readable : 3 ≤ width) (positive : 1 ≤ arity)
    (large : arity * (width-2) < m-2) : ¬ Build m width arity (sources m) := by
  intro built
  exact (build_bound wide readable positive large built).2.1 rfl

theorem singleton_observes_full {m : Nat} (wide : 3 ≤ m) : Own {0} (Blocks m (sources m)) := by
  intro a b reads
  rw [full_blocks wide,full_blocks wide,reads 0 (Finset.mem_singleton_self _)]

theorem every_fixed_budget_has_obstruction {width arity : Nat} (readable : 3 ≤ width) (positive : 1 ≤ arity) :
    let m := arity*(width-2)+3
    Own {0} (Blocks m (sources m)) ∧ ¬ Build m width arity (sources m) := by
  dsimp only
  refine ⟨singleton_observes_full (by omega),full_unbuildable (by omega) readable positive (by omega)⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier
