import ResidualLinearSevenBinary
import ResidualLinearPivotUnitBinaryNative
import ResidualProbeTrace

/-! Express a surviving singleton by its signed ternary source. -/
namespace CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors

open Cslib.Logic.PL Finset DistinctSupports
open ProjectionWidth ProjectionWidth.RelativeBorder
open PhaseSubclause (removeLiteral)
open LinearPivotUnitBinary (pins incident local_test_exact)
open SemanticSupport.SignedSaturation (smallRows)

set_option maxHeartbeats 700000

theorem restrict_permuted {ps qs : Row} (perm : ps.Perm qs)
    (distinct : (ps.map Prod.fst).Nodup) (f : CNF Nat) : f.restrictList ps = f.restrictList qs := by
  induction perm generalizing f with
  | nil => rfl
  | cons p _ ih =>
    simp only [CNF.restrictList_cons]
    exact ih (List.nodup_cons.mp distinct).2 _
  | swap p q tail =>
    have diff : q.1 ≠ p.1 := by
      have no := (List.nodup_cons.mp distinct).1
      exact fun eq => no (List.mem_cons.mpr (Or.inl eq))
    simp only [CNF.restrictList_cons]
    rw [Probe.restrict_comm _ diff]
  | trans p _ first second =>
    exact (first distinct f).trans (second ((p.map Prod.fst).nodup_iff.mp distinct) f)

private theorem nodup_names {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (used : r ∈ f) :
    (r.map Prod.fst).Nodup := by
  obtain ⟨len,card⟩ := shape.1 r used
  apply Twin.BinaryConsequences.nodup_of_full_card
  simpa only [support,List.length_map] using card.trans len.symm

private theorem opposite {u : Nat} {a : Bool} {r : Row} (contains : u ∈ support r) (off : (u,a) ∉ r) :
    (u,!a) ∈ r := by
  obtain ⟨⟨v,b⟩,seen,eq⟩ := support_mem.mp contains
  have vEq : v = u := eq
  subst v
  cases a <;> cases b <;> simp_all

theorem source_of_unit {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat} {a b : Bool}
    (apart : u ≠ v) {l : Literal Nat} (unit : [l] ∈ f.restrictList (twoPins u v a b)) :
    ∃ r ∈ f, l ∈ r ∧ (removeLiteral r l).Perm [(u,!a),(v,!b)] ∧ l.1 ≠ u ∧ l.1 ≠ v := by
  obtain ⟨mid,kept,offV,hV⟩ := CNF.mem_restrict.mp unit
  obtain ⟨r,used,offU,hU⟩ := CNF.mem_restrict.mp kept
  have localUnit : [l] ∈ CNF.restrictList ([r] : CNF Nat) (twoPins u v a b) :=
    CNF.mem_restrict.mpr ⟨mid,CNF.mem_restrict.mpr ⟨r,List.mem_cons_self,offU,hU⟩,offV,hV⟩
  obtain ⟨t,only,restricted⟩ := restrict_view localUnit
  have sameRow : t = r := List.mem_singleton.mp only
  subst t
  rw [HornPair.pins_pair] at restricted
  have remains : l ∈ withoutNames r {u,v} := restricted ▸ List.mem_cons_self
  have different : l.1 ∉ ({u,v} : Finset Nat) := by
    exact of_decide_eq_true (List.mem_filter.mp remains).2
  have lU : l.1 ≠ u := fun eq => different (by simp [eq])
  have lV : l.1 ≠ v := fun eq => different (by simp [eq])
  have covered : l ∈ r := (List.mem_filter.mp remains).1
  have anchorSub : support r ⊆ insert l.1 ({u,v} : Finset Nat) := by
    intro w hw
    by_cases inPair : w ∈ ({u,v} : Finset Nat)
    · exact Finset.mem_insert_of_mem inPair
    · have split : support ([l] : Row) = support r \ {u,v} := by rw [restricted,without_support]
      have singleton : support ([l] : Row) = {l.1} := by simp [support]
      rw [singleton] at split
      have equal : w = l.1 := Finset.mem_singleton.mp (split.symm ▸ Finset.mem_sdiff.mpr ⟨hw,inPair⟩)
      exact Finset.mem_insert.mpr (.inl equal)
  have anchor : support r = insert l.1 ({u,v} : Finset Nat) :=
    Finset.eq_of_subset_of_card_le anchorSub (by rw [(shape.1 r used).2]; simp [different,apart])
  have offVSource : (v,b) ∉ r := by
    intro h
    apply offV
    rw [← hU]
    apply List.mem_filter.mpr
    exact ⟨h,decide_eq_true (by simp [apart.symm])⟩
  have hitU : (u,!a) ∈ r := opposite (by simp [anchor]) offU
  have hitV : (v,!b) ∈ r := opposite (by simp [anchor]) offVSource
  have inBodyU : (u,!a) ∈ removeLiteral r l :=
    List.mem_filter.mpr ⟨hitU,bne_iff_ne.mpr (fun eq => lU (congrArg Prod.fst eq).symm)⟩
  have inBodyV : (v,!b) ∈ removeLiteral r l :=
    List.mem_filter.mpr ⟨hitV,bne_iff_ne.mpr (fun eq => lV (congrArg Prod.fst eq).symm)⟩
  have distinctBody : ([(u,!a),(v,!b)] : Row).Nodup := by simp [apart]
  have sub : ([(u,!a),(v,!b)] : Row) ⊆ removeLiteral r l := by
    intro q h
    rcases List.mem_pair.mp h with rfl | rfl
    · exact inBodyU
    · exact inBodyV
  have width : (removeLiteral r l).length ≤ 2 := by
    have filt : (removeLiteral r l).Sublist r := List.filter_sublist
    have less := lt_of_le_of_ne filt.length_le (fun eq =>
      (by simp [removeLiteral] : l ∉ removeLiteral r l) ((filt.eq_of_length eq).symm ▸ covered))
    have ternary := (shape.1 r used).1
    omega
  have same := (List.subperm_of_subset distinctBody sub).perm_of_length_le (by simpa using width)
  exact ⟨r,used,covered,same.symm,lU,lV⟩

private theorem complete_anchor {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (used : r ∈ f)
    {u v : Nat} {a b : Bool} {l : Literal Nat} (inRow : l ∈ r)
    (body : (removeLiteral r l).Perm [(u,!a),(v,!b)]) :
    r.Perm [l,(u,!a),(v,!b)] := by
  have nd := List.Nodup.of_map Prod.fst (nodup_names shape used)
  have filtered : removeLiteral r l = r.erase l := by
    rw [nd.erase_eq_filter]
    apply List.filter_congr
    intro t _
    simp
  have orig := List.perm_cons_erase inRow
  rw [← filtered] at orig
  exact orig.trans (body.cons l)

theorem unit_of_source {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (used : r ∈ f)
    {u v : Nat} {a b : Bool} {l : Literal Nat} (inRow : l ∈ r)
    (body : (removeLiteral r l).Perm [(u,!a),(v,!b)]) :
    [l] ∈ f.restrictList (twoPins u v a b) ∧ u ≠ v ∧ l.1 ≠ u ∧ l.1 ≠ v := by
  have full := complete_anchor shape used inRow body
  have nd : ([l.1,u,v] : List Nat).Nodup := (full.map Prod.fst).nodup_iff.mp (nodup_names shape used)
  have names := List.nodup_cons.mp nd
  have apart : u ≠ v := by simpa using names.2
  have lU : l.1 ≠ u := fun eq => names.1 (List.mem_cons.mpr (.inl eq))
  have lV : l.1 ≠ v := fun eq => names.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr eq)))
  have uq : (u,a) ≠ l := fun eq => lU (congrArg Prod.fst eq).symm
  have vq : (v,b) ≠ l := fun eq => lV (congrArg Prod.fst eq).symm
  have offU : (u,a) ∉ r := by
    rw [full.mem_iff]
    simp [Prod.mk.injEq,uq,apart]
  have offV : (v,b) ∉ r := by
    rw [full.mem_iff]
    simp [Prod.mk.injEq,vq,apart.symm]
  let mid := r.filter (fun t => decide (t ≠ (u,!a)))
  have survives : mid ∈ f.restrict u a := CNF.mem_restrict.mpr ⟨r,used,offU,rfl⟩
  have offMid : (v,b) ∉ mid := fun h => offV (List.mem_filter.mp h).1
  have permuted : (mid.filter (fun t => decide (t ≠ (v,!b)))).Perm [l] := by
    have p := (full.filter (fun t => decide (t ≠ (u,!a)))).filter
      (fun t => decide (t ≠ (v,!b)))
    have first : l ≠ (u,!a) := fun eq => lU (congrArg Prod.fst eq)
    have second : l ≠ (v,!b) := fun eq => lV (congrArg Prod.fst eq)
    simpa [mid,Prod.mk.injEq,first,second,apart.symm] using p
  exact ⟨CNF.mem_restrict.mpr ⟨mid,survives,offMid,List.perm_singleton.mp permuted⟩,apart,lU,lV⟩

end CanonicalResidual.LinearTwoPinMinimum.SevenBinary.Anchors
