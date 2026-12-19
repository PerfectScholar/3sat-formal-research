import ResidualLinearSevenSigns

namespace CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams

open Cslib.Logic.PL Finset DistinctSupports

private theorem encode_bound {xs : List Nat} {k : Nat} (all : ∀ v ∈ xs,v < k) : encode xs < 2 ^ k := by
  induction xs with
  | nil => exact Nat.two_pow_pos _
  | cons v vs ih =>
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (all v List.mem_cons_self))
      (ih (fun w hw => all w (List.mem_cons_of_mem _ hw)))

/-- Transfer a verified compact support family back to clauses on the original variable names. -/
theorem sat_of_mask_cover {f : Rows} (linear : Linear f)
    (sizes : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3)
    (cap : (alphabet f).card ≤ 6) {d : Nat}
    (degree : ∀ v, ((binaries f).filter fun r => v ∈ support r).card ≤ d)
    (cover : ∀ s : Finset Nat, s.card = f.card →
      (∀ m ∈ s, m < 2 ^ (alphabet f).card ∧ (width m = 2 ∨ width m = 3)) →
      (∀ m ∈ s, ∀ n ∈ s, m ≠ n → width (m &&& n) ≤ 1) →
      (s.filter fun r => width r = 3).card = (triples f).card →
      (∀ v < 6, ((s.filter fun r => width r = 2).filter fun r => r.testBit v).card ≤ d) →
        SignedLive s.toList) : Sat f := by
  classical
  let ns := alphabet f
  let equivalence := ns.equivFinOfCardEq (rfl : ns.card = ns.card)
  let label (v : Nat) : Nat := if hv : v ∈ ns then (equivalence ⟨v,hv⟩).val else 0
  let mask (r : Clause Nat) : Nat := encode ((support r).toList.map label)
  let compact := f.image mask
  have toNs : ∀ r ∈ f, support r ⊆ ns := fun r hr _ hx => Finset.mem_biUnion.mpr ⟨r,hr,hx⟩
  have small {x : Nat} (hx : x ∈ ns) : label x < ns.card := by
    simp only [label,dite_eq_left hx]
    exact Fin.isLt _
  have bounded {x : Nat} (hx : x ∈ ns) : label x < 6 := (small hx).trans_le cap
  have inj : Set.InjOn label (ns : Set Nat) := by
    intro x hx y hy same
    change x ∈ ns at hx
    change y ∈ ns at hy
    have equal : equivalence ⟨x,hx⟩ = equivalence ⟨y,hy⟩ := Fin.ext
      (by simpa only [label,dite_eq_left hx,dite_eq_left hy] using same)
    exact congrArg Subtype.val (equivalence.injective equal)
  have maskBound (r : Clause Nat) (hr : r ∈ f) : mask r < 2 ^ ns.card := by
    apply encode_bound
    intro v used
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    exact small (toNs r hr (Finset.mem_toList.mp hx))
  have bit (r : Clause Nat) (v : Nat) : (mask r).testBit v = true ↔ ∃ x ∈ support r,label x = v := by
    change (encode ((support r).toList.map label)).testBit v = true ↔ _
    rw [encode_bit,List.mem_map]
    exact exists_congr fun _ => and_congr_left' Finset.mem_toList
  have width_eq (r : Clause Nat) (hr : r ∈ f) : width (mask r) = (support r).card := by
    have same : (names (mask r)).toFinset = (support r).image label := by
      ext v
      rw [List.mem_toFinset,mem_names,bit,Finset.mem_image]
      exact and_iff_right_of_imp (fun ⟨_,hx,eq⟩ => eq ▸ bounded (toNs r hr hx))
    have nodup : (names (mask r)).Nodup := (List.nodup_range).filter _
    have localInj : Set.InjOn label ↑(support r) := fun _ hx _ hy eq => inj (toNs r hr hx) (toNs r hr hy) eq
    rw [width,← List.toFinset_card_of_nodup nodup,same,Finset.card_image_of_injOn localInj]
  have meet_eq (r s : Clause Nat) (hr : r ∈ f) (hs : s ∈ f) :
      width (mask r &&& mask s) = ((support r) ∩ (support s)).card := by
    have same : (names (mask r &&& mask s)).toFinset = (support r ∩ support s).image label := by
      ext v
      rw [List.mem_toFinset,mem_names,Nat.testBit_and,Bool.and_eq_true_iff,bit,bit,Finset.mem_image]
      constructor
      · rintro ⟨_,⟨x,hx,xv⟩,y,hy,yv⟩
        have equal := inj (toNs r hr hx) (toNs s hs hy) (xv.trans yv.symm)
        exact ⟨x,Finset.mem_inter.mpr ⟨hx,equal.symm ▸ hy⟩,xv⟩
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨left,right⟩ := Finset.mem_inter.mp hx
        exact ⟨bounded (toNs r hr left),⟨x,left,rfl⟩,x,right,rfl⟩
    have nodup : (names (mask r &&& mask s)).Nodup := (List.nodup_range).filter _
    have localInj : Set.InjOn label ↑(support r ∩ support s) := fun _ hx _ hy eq =>
      inj (toNs r hr (Finset.mem_inter.mp hx).1) (toNs r hr (Finset.mem_inter.mp hy).1) eq
    rw [width,← List.toFinset_card_of_nodup nodup,same,Finset.card_image_of_injOn localInj]
  have maskInj : Set.InjOn mask (f : Set (Clause Nat)) := by
    intro r hr s hs same
    by_contra distinct
    have limit := linear r hr s hs distinct
    rw [← meet_eq r s hr hs,same,Nat.and_self,width_eq s hs] at limit
    have enough := (sizes s hs).1
    omega
  have compactSize : compact.card = f.card := Finset.card_image_of_injOn maskInj
  have proper (m : Nat) (hm : m ∈ compact) : m < 2 ^ ns.card ∧ (width m = 2 ∨ width m = 3) := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hm
    have limits := sizes r hr
    refine ⟨maskBound r hr,?_⟩
    rw [width_eq r hr]
    omega
  have paired (m : Nat) (hm : m ∈ compact) (n : Nat) (hn : n ∈ compact) (apart : m ≠ n) :
      width (m &&& n) ≤ 1 := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hn
    rw [meet_eq r s hr hs]
    exact linear r hr s hs (fun eq => apart (congrArg mask eq))
  have filtered (p : Clause Nat → Prop) (test : Nat → Prop) [DecidablePred p] [DecidablePred test]
      (same : ∀ r ∈ f,test (mask r) ↔ p r) : compact.filter test = (f.filter p).image mask := by
    ext m
    constructor
    · intro used
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp used).1
      exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,(same r hr).mp (Finset.mem_filter.mp used).2⟩,rfl⟩
    · intro used
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp used
      obtain ⟨old,yes⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,old,rfl⟩,(same r old).mpr yes⟩
  have tri : (compact.filter fun r => width r = 3).card = (triples f).card := by
    have exactSet := filtered (fun r => (support r).card = 3) (fun r => width r = 3) (fun r hr => by rw [width_eq r hr])
    rw [exactSet,Finset.card_image_of_injOn (maskInj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    rfl
  have deg (v : Nat) (_ : v < 6) : ((compact.filter fun r => width r = 2).filter fun r => r.testBit v).card ≤ d := by
    by_cases inside : v < ns.card
    · let x := (equivalence.symm ⟨v,inside⟩).val
      have xUsed : x ∈ ns := (equivalence.symm ⟨v,inside⟩).property
      have xMaps : label x = v := by
        have original : (⟨x,xUsed⟩ : ns) = equivalence.symm ⟨v,inside⟩ := Subtype.ext rfl
        simp only [label,dite_eq_left xUsed,original,Equiv.apply_symm_apply]
      have same (r : Clause Nat) (hr : r ∈ f) :
          (width (mask r) = 2 ∧ (mask r).testBit v = true) ↔ ((support r).card = 2 ∧ x ∈ support r) := by
        rw [width_eq r hr,bit]
        refine and_congr_right fun _ => ⟨?_,fun used => ⟨x,used,xMaps⟩⟩
        rintro ⟨y,hy,maps⟩
        exact inj (toNs r hr hy) xUsed (maps.trans xMaps.symm) ▸ hy
      have exactSet := filtered (fun r => (support r).card = 2 ∧ x ∈ support r)
        (fun m => width m = 2 ∧ m.testBit v = true) same
      rw [Finset.filter_filter,exactSet,Finset.card_image_of_injOn (maskInj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      simpa only [binaries,Finset.filter_filter] using degree x
    · have empty : ((compact.filter fun r => width r = 2).filter fun r => r.testBit v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨allowed,appears⟩ := Finset.mem_filter.mp hm
        have smallMask := (proper m (Finset.mem_filter.mp allowed).1).1
        have missing := Nat.testBit_lt_two_pow (smallMask.trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)))
        exact Bool.false_ne_true (missing.symm.trans appears)
      simp [empty]
  have lives := cover compact compactSize proper paired tri deg
  let recoverRow := Function.invFunOn mask (f : Set (Clause Nat))
  let recoverName := Function.invFunOn label (ns : Set Nat)
  have backRow := maskInj.leftInvOn_invFunOn
  have backName := inj.leftInvOn_invFunOn
  let sign (m v : Nat) : Bool := decide ((recoverName v,true) ∈ recoverRow m)
  obtain ⟨a,model⟩ := lives sign
  refine ⟨fun x => a (label x),fun r hr => ?_⟩
  have represented : mask r ∈ compact.toList := Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
  obtain ⟨v,appears,yes⟩ := model (mask r) represented
  obtain ⟨x,used,rfl⟩ := (bit r v).mp (mem_names.mp appears).2
  have agrees : a (label x) = decide ((x,true) ∈ r) := by
    simpa only [sign,recoverName,recoverRow,backName (toNs r hr used),backRow hr] using yes
  apply (Clause.eval_eq_true_iff ..).mpr
  by_cases pos : (x,true) ∈ r
  · exact ⟨(x,true),pos,agrees.trans (decide_eq_true pos)⟩
  · obtain ⟨⟨y,b⟩,has,eq⟩ := support_mem.mp used
    have equal : y = x := eq
    subst y
    cases b
    · exact ⟨(x,false),has,agrees.trans (decide_eq_false pos)⟩
    · exact (pos has).elim

theorem seven_six_names_sat {f : Rows} (linear : Linear f)
    (sizes : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3) (rows : f.card = 7)
    (six : (alphabet f).card = 6) (low : 1 ≤ (triples f).card) (high : (triples f).card ≤ 4)
    (degree : ∀ v, ((binaries f).filter fun r => v ∈ support r).card ≤ 2) : Sat f := by
  apply sat_of_mask_cover linear sizes six.le degree
  intro s size proper pairing tri deg
  exact covered_signed (size.trans rows) (fun m hm => by simpa [six] using proper m hm)
    pairing deg (tri.symm ▸ low) (tri.symm ▸ high)

end CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams
