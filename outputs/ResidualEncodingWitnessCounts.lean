import ResidualPositiveWitnessTriangleShape

/-! Every witness occurrence has exactly one owner of each sign in the full encoding. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness

open Cslib.Logic.PL
open Padding (Gadget pad freshName)
open LinearEncoding (Indexed original)
open DistinctSupports (support_mem)

set_option maxHeartbeats 1100000

private theorem site_list_unique (f : CNF Nat) : (sites f).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    exact List.nodup_range.map (fun _ _ eq => congrArg Prod.snd eq)
  · apply (List.pairwise_map.mp (List.nodup_zipIdx_map_snd f)).imp
    intro p q ne
    change List.Disjoint (slots p) (slots q)
    rw [List.disjoint_left]
    intro s hs ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨k,_,eq⟩ := List.mem_map.mp ht
    exact ne (congrArg (fun s : Site => s.1.2) eq.symm)

private theorem tagCopy (s : Site) : copy s % 4 = 1 := by unfold copy; omega

private theorem center_member {f : CNF Nat} {p : Indexed} (hp : p ∈ f.zipIdx)
    {s : Site} (hs : s ∈ sites f) (b : Bool) :
    (copy s,b) ∈ core p ↔ p = s.1 ∧ b = true := by
  constructor
  · intro used
    obtain ⟨j,hj,eq⟩ := core_slot used
    have same := copies_distinct hs (site_mem.mpr ⟨hp,hj⟩) (congrArg Prod.fst eq)
    exact ⟨(congrArg Prod.fst same).symm,congrArg Prod.snd eq⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨_,within⟩ := site_mem.mp hs
    rcases s with ⟨p,j⟩
    have slots : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases slots with rfl | rfl | rfl <;> simp [core]

private theorem link_member {f : CNF Nat} (g : Gadget) {s t : Site}
    (hs : s ∈ sites f) (ht : t ∈ sites f) (b : Bool) :
    (copy s,b) ∈ link g t ↔ t = s ∧ b = false := by
  constructor
  · intro used
    simp only [link,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with own | source | padLiteral
    · exact ⟨(copies_distinct hs ht (congrArg Prod.fst own)).symm,congrArg Prod.snd own⟩
    · have same : copy s % 2 = original (reads t).1 % 2 := congrArg (· % 2) (congrArg Prod.fst source)
      rw [copies_odd,source_even] at same
      contradiction
    · have same : copy s % 4 = (guard g t).1 % 4 := congrArg (· % 4) (congrArg Prod.fst padLiteral)
      rw [tagCopy,show (guard g t).1 % 4 = 3 from Padding.newName_tag ..] at same
      contradiction
  · rintro ⟨rfl,rfl⟩
    exact List.mem_cons_self

private theorem absent_in_pad {g : Gadget} {s t : Site} {r : Clause Nat}
    (hr : r ∈ pad g (key t)) (b : Bool) : (copy s,b) ∉ r := by
  intro hit
  obtain ⟨v,_,eq⟩ := Padding.pad_names hr (support_mem.mpr ⟨(copy s,b),hit,rfl⟩)
  have same := congrArg (· % 4) eq
  rw [tagCopy,Padding.newName_tag] at same
  contradiction

private theorem singleton_count {α : Type} [DecidableEq α] {xs : List α} (unique : xs.Nodup)
    {x : α} (seen : x ∈ xs) : (xs.filter (fun y => decide (y = x))).length = 1 := by
  let chosen := xs.filter (fun y => decide (y = x))
  have present : x ∈ chosen := List.mem_filter.mpr ⟨seen,by simp⟩
  have sub : chosen ⊆ [x] := fun y used =>
    List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp used).2)
  have upper : chosen.length ≤ 1 := by
    simpa only [List.length_singleton] using ((show chosen.Nodup from unique.filter _).length_le_of_subset sub)
  have lower := List.length_pos_of_mem present
  change chosen.length = 1
  omega

theorem encoding_copy_count (g : Gadget) {f : CNF Nat} {s : Site} (hs : s ∈ sites f) (b : Bool) :
    AutarkyProfile.occurrences (encode g f) (copy s,b) = 1 := by
  have center :
      ((f.zipIdx.map core).filter (fun r => r.contains (copy s,b))).length =
        if b then 1 else 0 := by
    rw [List.filter_map,List.length_map]
    change (f.zipIdx.filter (fun p => (core p).contains (copy s,b))).length = _
    have rewrite : f.zipIdx.filter (fun p => (core p).contains (copy s,b)) =
        f.zipIdx.filter (fun p => decide (p = s.1 ∧ b = true)) := by
      apply List.filter_congr
      intro p hp
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem,decide_eq_true_eq]
      exact center_member hp hs b
    rw [rewrite]
    cases b
    · simp
    · simpa only [ite_true,and_true,decide_true] using
        singleton_count ((List.nodup_zipIdx_map_snd f).of_map _) (site_mem.mp hs).1
  have relay :
      (((sites f).map (link g)).filter (fun r => r.contains (copy s,b))).length =
        if b then 0 else 1 := by
    rw [List.filter_map,List.length_map]
    change ((sites f).filter (fun t => (link g t).contains (copy s,b))).length = _
    have rewrite : (sites f).filter (fun t => (link g t).contains (copy s,b)) =
        (sites f).filter (fun t => decide (t = s ∧ b = false)) := by
      apply List.filter_congr
      intro t ht
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem,decide_eq_true_eq]
      exact link_member g hs ht b
    rw [rewrite]
    cases b
    · simpa only [Bool.false_eq_true,ite_false,and_true] using singleton_count (site_list_unique f) hs
    · simp
  have pads : ((sites f).flatMap (fun t => pad g (key t))).filter (fun r => r.contains (copy s,b)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨t,_,listed⟩ := List.mem_flatMap.mp used
    exact fun there => absent_in_pad listed b (List.contains_iff_mem.mp there)
  simp only [AutarkyProfile.occurrences,encode,skeleton,List.filter_append,List.length_append,center,relay,pads,
    List.length_nil,Nat.add_zero]
  cases b <;> decide

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.Witness
