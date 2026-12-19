import ResidualCNFPinHall

/-! Protecting additional names makes the least maximum-deficit row set grow monotonically. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open ConflictTransversal.ClassRelaxation (Color)
open ChoiceCapacity.HallCore
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)

private def allowed (reserved : List Nat) : Color → Bool
  | .inl v => !reserved.contains v
  | .inr _ => false

private theorem allowed_iff (reserved : List Nat) (c : Color) :
    allowed reserved c = true ↔ ∃ v, c = Sum.inl v ∧ v ∉ reserved := by
  cases c <;> simp [allowed]

private theorem neighbors_filter (f : CNF Nat) {old new : List Nat} (more : old ⊆ new)
    (s : Finset (Index (f,old))) :
    neighbors (colors (encode (f,new))) s =
      (neighbors (colors (encode (f,old))) s).filter (fun c => allowed new c = true) := by
  classical
  apply Finset.ext
  intro c
  constructor
  · intro active
    obtain ⟨i,used,has⟩ := Finset.mem_biUnion.mp active
    obtain ⟨v,rfl,free,b,seen⟩ := (row_color (p := (f,new)) i _).mp has
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,used,?_⟩,(allowed_iff _ _).mpr ⟨v,rfl,free⟩⟩
    exact (row_color (p := (f,old)) i _).mpr ⟨v,rfl,fun denied => free (more denied),b,seen⟩
  · intro filtered
    obtain ⟨near,permit⟩ := Finset.mem_filter.mp filtered
    obtain ⟨i,used,has⟩ := Finset.mem_biUnion.mp near
    obtain ⟨v,rfl,free⟩ := (allowed_iff _ _).mp permit
    obtain ⟨w,eq,_,b,seen⟩ := (row_color (p := (f,old)) i _).mp has
    have same : v = w := Sum.inl.inj eq
    subst w
    exact Finset.mem_biUnion.mpr ⟨i,used,(row_color (p := (f,new)) i _).mpr ⟨v,rfl,free,b,seen⟩⟩

private theorem neighbors_mono {I C : Type} [DecidableEq I] [DecidableEq C]
    (t : I → Finset C) {s u : Finset I} (sub : s ⊆ u) : neighbors t s ⊆ neighbors t u := by
  intro c used
  obtain ⟨i,seen,contains⟩ := Finset.mem_biUnion.mp used
  exact Finset.mem_biUnion.mpr ⟨i,sub seen,contains⟩

theorem index_mono {f : CNF Nat} {old new : List Nat} (more : old ⊆ new)
    (i : Index (f,old)) (used : i.val ∈ indices (f,old)) : i.val ∈ indices (f,new) := by
  classical
  obtain ⟨d,s,upper,attained,least,here⟩ := index_characterization (f,old)
  obtain ⟨e,t,upper',attained',_,here'⟩ := index_characterization (f,new)
  let lost (w : Finset (Index (f,old))) := (neighbors (colors (encode (f,old))) w).filter
    (fun c => ¬ allowed new c)
  have gap_difference (w : Finset (Index (f,old))) :
      gap (colors (encode (f,new))) w = gap (colors (encode (f,old))) w + ((lost w).card : Int) := by
    let base := neighbors (colors (encode (f,old))) w
    let stays := base.filter (fun c => allowed new c = true)
    have part : stays.card + (lost w).card = base.card := Finset.card_filter_add_card_filter_not _
    have arith : (w.card : Int) - (stays.card : Int) =
        (w.card : Int) - (base.card : Int) + ((lost w).card : Int) := by omega
    have h : (neighbors (colors (encode (f,new))) w) = stays := neighbors_filter f more w
    unfold gap
    rw [h]
    exact arith
  have inc : (lost t).card ≤ (lost (s ∪ t)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (neighbors_mono _ Finset.subset_union_right))
  have law := gap_supermodular (colors (encode (f,old))) s t
  have unionBound := upper' (s ∪ t)
  have interBound := upper (s ∩ t)
  have newAt := (gap_difference t).symm.trans attained'
  have newUpper := (gap_difference (s ∪ t)).symm.trans_le unionBound
  have maxOld : gap (colors (encode (f,old))) (s ∩ t) = (d : Int) := by omega
  have sub : s ⊆ t := fun j h => (Finset.mem_inter.mp (least _ maxOld h)).2
  exact (here' i).mpr (sub ((here i).mp used))

theorem trim_mono {f : CNF Nat} {old new : List Nat} (more : old ⊆ new) :
    trim (f,old) ⊆ trim (f,new) := by
  intro r seen
  obtain ⟨i,used,eq⟩ := trim_rows.mp seen
  exact trim_rows.mpr ⟨i,index_mono more i used,eq⟩

end CanonicalResidual.CNFPinHall
