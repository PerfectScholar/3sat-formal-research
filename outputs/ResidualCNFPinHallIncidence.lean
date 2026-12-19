import ResidualCNFPinHallProjection
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! A degree comparison decides when the existing matching reduction
erases every row, and when it must retain every row. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open ConflictTransversal.ClassRelaxation (Color)
open ChoiceCapacity.HallCore (neighbors gap)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)

set_option maxHeartbeats 3300000
set_option maxRecDepth 17500

theorem trim_empty_iff_hall (p : Problem) : trim p = [] ↔
    ∀ rows : Finset (Index p),rows.card ≤ (neighbors (colors (encode p)) rows).card := by
  obtain ⟨d,s,upper,maximal,least,chosen⟩ := index_characterization p
  constructor
  · intro empty rows
    have absent : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have found := (trim_rows (r := rowAt p i)).mpr ⟨i,(chosen i).mpr hi,rfl⟩
      simp [empty] at found
    have zero : d = 0 := by simpa [absent,gap,neighbors] using maximal.symm
    have bound := upper rows
    simp only [zero,Nat.cast_zero,gap] at bound
    omega
  · intro all
    have zero : d = 0 := by
      have bound := all s
      unfold gap at maximal
      omega
    have empty : s ⊆ ∅ := least ∅ (by simp [zero,gap,neighbors])
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨i,hi,_⟩ := trim_rows.mp used
    exact Finset.notMem_empty i (empty ((chosen i).mp hi))

private theorem bank_full_of_unique (p : Problem)
    (unique : ∀ s : Finset (Index p),s ≠ univ → gap (colors (encode p)) s < gap (colors (encode p)) univ) :
    trim p = p.1 := by
  obtain ⟨_,core,upper,maximal,_,chosen⟩ := index_characterization p
  have all : core = univ := by
    by_contra missing
    have strict := unique core missing
    have no := upper univ
    omega
  unfold trim retain
  rw [List.filter_eq_self.mpr]
  · exact List.zipIdx_map_fst 0 p.1
  · intro x used
    obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp used)
    let i : Index p := ⟨x.2,(encode_length p).symm ▸ inside⟩
    exact List.contains_iff_mem.mpr ((chosen i).mpr (by simp [all]))

theorem trim_empty_of_degrees (p : Problem) (d : Nat) (positive : 0 < d)
    (rowDegree : ∀ i : Index p,d ≤ (colors (encode p) i).card)
    (nameDegree : ∀ c ∈ neighbors (colors (encode p)) univ,
      (univ.filter (fun i : Index p => c ∈ colors (encode p) i)).card ≤ d) : trim p = [] := by
  apply (trim_empty_iff_hall p).mpr
  intro s
  let t := colors (encode p)
  let r : Index p → Color → Prop := fun i c => c ∈ t i
  have left : ∀ i ∈ s,d ≤ ((neighbors t s).bipartiteAbove r i).card := by
    intro i hi
    have full : (neighbors t s).bipartiteAbove r i = t i := by
      ext c
      simp only [mem_bipartiteAbove,r,neighbors,mem_biUnion]
      exact ⟨And.right,fun yes => ⟨⟨i,hi,yes⟩,yes⟩⟩
    rw [full]
    exact rowDegree i
  have right : ∀ c ∈ neighbors t s,(s.bipartiteBelow r c).card ≤ d := by
    intro c used
    obtain ⟨i,_,inI⟩ := Finset.mem_biUnion.mp used
    have all : c ∈ neighbors t univ := Finset.mem_biUnion.mpr ⟨i,mem_univ _,inI⟩
    exact (card_le_card (filter_subset_filter _ (subset_univ s))).trans (nameDegree c all)
  have count := Finset.card_mul_le_card_mul r left right
  exact Nat.le_of_mul_le_mul_right count positive

theorem trim_projects_every_boundary_of_degrees (p : Problem) (d : Nat) (positive : 0 < d)
    (rowDegree : ∀ i : Index p,d ≤ (colors (encode p) i).card)
    (nameDegree : ∀ c ∈ neighbors (colors (encode p)) univ,
      (univ.filter (fun i : Index p => c ∈ colors (encode p) i)).card ≤ d)
    (a : Nat → Bool) : ∃ b : Nat → Bool,(∀ v ∈ p.2,b v = a v) ∧ p.1.eval b = true := by
  have empty := trim_empty_of_degrees p d positive rowDegree nameDegree
  obtain ⟨b,agree,model⟩ := (trim_projection p a).mp (by simp [empty])
  exact ⟨b,by simpa [boundary,empty,CNF.vars] using agree,model⟩

theorem trim_full_of_dense_degrees (p : Problem) (d k : Nat) (larger : d < k)
    (rowDegree : ∀ i : Index p,(colors (encode p) i).card ≤ d)
    (nameDegree : ∀ c ∈ neighbors (colors (encode p)) univ,
      k ≤ (univ.filter (fun i : Index p => c ∈ colors (encode p) i)).card) : trim p = p.1 := by
  apply bank_full_of_unique p
  intro s proper
  let t := colors (encode p)
  let off := (univ : Finset (Index p)) \ s
  let missing := neighbors t univ \ neighbors t s
  let r : Index p → Color → Prop := fun i c => c ∈ t i
  have left : ∀ i ∈ off,(missing.bipartiteAbove r i).card ≤ d := by
    intro i _
    have incl : missing.bipartiteAbove r i ⊆ t i := by
      intro c h
      simp only [mem_bipartiteAbove,r] at h
      exact h.2
    exact (card_le_card incl).trans (rowDegree i)
  have right : ∀ c ∈ missing,k ≤ (off.bipartiteBelow r c).card := by
    intro c used
    obtain ⟨live,absent⟩ := mem_sdiff.mp used
    have all : off.bipartiteBelow r c = univ.filter (fun i : Index p => c ∈ t i) := by
      ext i
      simp only [mem_bipartiteBelow,r,mem_filter,mem_univ,true_and,off,mem_sdiff]
      exact ⟨And.right,fun yes => ⟨fun hi => absent (mem_biUnion.mpr ⟨i,hi,yes⟩),yes⟩⟩
    rw [all]
    exact nameDegree c live
  have count := Finset.card_mul_le_card_mul' r right left
  have on : 0 < off.card := by
    apply card_pos.mpr
    obtain ⟨i,_,bad⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ s,proper⟩)
    exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,bad⟩⟩
  have expensive : missing.card < off.card := by
    by_contra! tooMany
    have more := Nat.mul_le_mul_right k tooMany
    have strict := Nat.mul_lt_mul_of_pos_left larger on
    exact (Nat.not_lt_of_ge (more.trans count)) strict
  have below : neighbors t s ⊆ neighbors t univ := by
    intro c used
    obtain ⟨i,_,inI⟩ := mem_biUnion.mp used
    exact mem_biUnion.mpr ⟨i,mem_univ _,inI⟩
  have namesCount : missing.card + (neighbors t s).card = (neighbors t univ).card :=
    card_sdiff_add_card_eq_card below
  have rowsCount : off.card + s.card = (univ : Finset (Index p)).card :=
    card_sdiff_add_card_eq_card (subset_univ s)
  unfold gap
  change (s.card : Int) - (neighbors t s).card < ((univ : Finset (Index p)).card : Int) - (neighbors t univ).card
  omega

end CanonicalResidual.CNFPinHall
