import ResidualSignedChoiceHallPairSaturation
import Mathlib.Data.Finset.Powerset

/-! Only exceptional variables need individual allocation when demand is close to saturation. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]

def unreserved (required : Finset K) {J : Type*} [Fintype J] (pick : J → K) : Finset K :=
  required \ Finset.univ.image pick

def SaturationCompletion (required : Finset K) (opts : I → Bool → Finset K) (marked : Finset I) : Prop :=
  ∃ pick : {i // i ∈ marked} → K, Function.Injective pick ∧
    (∀ i, pick i ∈ alternatives opts i.val) ∧
    (unreserved required pick).card = 2 * Fintype.card {i // i ∉ marked} ∧
    Feasible (unreserved required pick) (fun (i : {v // v ∉ marked}) => opts i.val)

theorem saturation_completion_bound {required : Finset K} {opts : I → Bool → Finset K}
    {marked : Finset I} (cert : SaturationCompletion required opts marked) :
    marked.card ≤ 2 * Fintype.card I - required.card := by
  obtain ⟨pick,_,_,size,_⟩ := cert
  have rest : Fintype.card {i // i ∉ marked} = Fintype.card I - marked.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have removed : (required ∩ Finset.univ.image pick).card ≤ marked.card := by
    calc
      _ ≤ (Finset.univ.image pick).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ (Finset.univ : Finset {i // i ∈ marked}).card := Finset.card_image_le
      _ = marked.card := by simp
  have total := Finset.card_sdiff_add_card_inter required (Finset.univ.image pick)
  change (unreserved required pick).card + (required ∩ Finset.univ.image pick).card = _ at total
  rw [size,rest] at total
  have room := Finset.card_le_univ marked
  omega

theorem feasible_marks_deficit {required : Finset K} {opts : I → Bool → Finset K}
    (cap : ∀ i b, (opts i b).card ≤ 2) (feasible : Feasible required opts) :
    ∃ marked : Finset I, SaturationCompletion required opts marked := by
  classical
  obtain ⟨chosen,sign,plan,pick,inj,offers,hits⟩ := find_pairs cap feasible
  let marked := (Finset.univ : Finset I) \ chosen
  have mark (i : I) : i ∈ marked ↔ i ∉ chosen := by simp [marked]
  let exceptional (i : {v // v ∈ marked}) : {v // v ∉ chosen} := ⟨i.val,(mark _).mp i.property⟩
  let full (i : {v // v ∉ marked}) : {v // v ∈ chosen} :=
    ⟨i.val,by simpa [mark] using i.property⟩
  let selected (i : {v // v ∈ marked}) := pick (exceptional i)
  obtain ⟨count,inside⟩ := pair_slots_exact_count plan
  have exactRest : unreserved required selected = pairedSlots opts chosen sign := by
    ext k
    constructor
    · intro needed
      obtain ⟨demand,unpicked⟩ := Finset.mem_sdiff.mp needed
      by_contra unused
      obtain ⟨i,hit⟩ := hits k (Finset.mem_sdiff.mpr ⟨demand,unused⟩)
      exact unpicked (Finset.mem_image.mpr ⟨⟨i.val,(mark _).mpr i.property⟩,Finset.mem_univ _,hit⟩)
    · intro used
      refine Finset.mem_sdiff.mpr ⟨inside used,fun covered => ?_⟩
      obtain ⟨i,_,hit⟩ := Finset.mem_image.mp covered
      have taken : selected i ∈ pairedSlots opts chosen sign := hit.symm ▸ used
      exact (Finset.mem_sdiff.mp (offers (exceptional i))).2 taken
  have remaining : Fintype.card {v // v ∉ marked} = chosen.card := by
    let equiv : {v // v ∉ marked} ≃ {v // v ∈ chosen} :=
      { toFun := full
        invFun := fun i => ⟨i.val,fun yes => (mark _).mp yes i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr equiv
  refine ⟨marked,selected,fun i j eq => Subtype.ext (congrArg (fun v : {v // v ∉ chosen} => v.val) (inj eq)),
    fun i => (Finset.mem_sdiff.mp (offers (exceptional i))).1,?_,?_⟩
  · rw [exactRest,count,remaining]
  · let tailOpts (i : {v // v ∉ marked}) := opts i.val
    have sat : (unreserved required selected).card = 2 * Fintype.card {v // v ∉ marked} := by
      rw [exactRest,count,remaining]
    apply (saturation_exact (opts := tailOpts) sat (fun i b => cap i.val b)).2
    refine ⟨fun i => sign i.val,fun i => ⟨(plan.1 i.val (full i).property).1,?_⟩,?_⟩
    · rw [exactRest]
      exact fun k hitsSlot => Finset.mem_biUnion.mpr ⟨i.val,(full i).property,hitsSlot⟩
    · intro i _ j _ distinct
      exact plan.2 (full i).property (full j).property (fun eq => distinct (Subtype.ext eq))

theorem marks_complete {required : Finset K} {opts : I → Bool → Finset K} {marked : Finset I}
    (cap : ∀ i b, (opts i b).card ≤ 2) (cert : SaturationCompletion required opts marked) :
    Feasible required opts := by
  classical
  obtain ⟨pick,inj,offered,size,solved⟩ := cert
  obtain ⟨sign,layout⟩ := (saturation_exact size (fun (i : {v // v ∉ marked}) b => cap i.val b)).1 solved
  obtain ⟨rest,restInj,restOffered,restCovers⟩ := layout_gives_allocation size layout
  let finalPick (i : I) := if hm : i ∈ marked then pick ⟨i,hm⟩ else rest ⟨i,hm⟩
  let finalSign (i : I) := if hm : i ∈ marked then decide (pick ⟨i,hm⟩ ∈ opts i true) else sign ⟨i,hm⟩
  have permitted (i : I) : finalPick i ∈ opts i (finalSign i) := by
    by_cases found : i ∈ marked
    · by_cases high : pick ⟨i,found⟩ ∈ opts i true
      · simp [finalPick,finalSign,found,high]
      · have low := (Finset.mem_union.mp (offered ⟨i,found⟩)).resolve_right high
        simpa [finalPick,finalSign,found,high] using low
    · simpa [finalPick,finalSign,found] using restOffered ⟨i,found⟩
  have apart (i : {v // v ∈ marked}) (j : {v // v ∉ marked}) : pick i ≠ rest j := by
    intro same
    have free := (Finset.mem_sdiff.mp ((layout.1 j).2 (restOffered j))).2
    exact free (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,same⟩)
  refine ⟨finalSign,finalPick,?_,permitted,?_⟩
  · intro i j same
    by_cases hi : i ∈ marked <;> by_cases hj : j ∈ marked
    · exact congrArg Subtype.val (inj (by simpa [finalPick,hi,hj] using same))
    · exact (apart ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [finalPick,hi,hj] using same)).elim
    · exact (apart ⟨j,hj⟩ ⟨i,hi⟩ (by simpa [finalPick,hi,hj] using same.symm)).elim
    · exact congrArg Subtype.val (restInj (by simpa [finalPick,hi,hj] using same))
  · intro k needed
    by_cases picked : k ∈ Finset.univ.image pick
    · obtain ⟨i,_,same⟩ := Finset.mem_image.mp picked
      exact ⟨i.val,by simpa [finalPick,i.property,same] using permitted i.val⟩
    · obtain ⟨i,used⟩ := restCovers k (Finset.mem_sdiff.mpr ⟨needed,picked⟩)
      exact ⟨i.val,by simpa [finalSign,i.property] using used⟩

theorem deficit_exact {required : Finset K} {opts : I → Bool → Finset K}
    (cap : ∀ i b, (opts i b).card ≤ 2) :
    Feasible required opts ↔ ∃ marked : Finset I,
      marked.card ≤ 2 * Fintype.card I - required.card ∧ SaturationCompletion required opts marked := by
  constructor
  · intro yes
    obtain ⟨marked,cert⟩ := feasible_marks_deficit cap yes
    exact ⟨marked,saturation_completion_bound cert,cert⟩
  · rintro ⟨_,_,cert⟩
    exact marks_complete cap cert

theorem one_deficit_exact {required : Finset K} {opts : I → Bool → Finset K}
    (size : required.card + 1 = 2 * Fintype.card I) (cap : ∀ i b, (opts i b).card ≤ 2) :
    Feasible required opts ↔ ∃ i k, k ∈ required ∧ k ∈ alternatives opts i ∧
      Feasible (required.erase k) (fun (v : {v // v ∉ ({i} : Finset I)}) => opts v.val) := by
  constructor
  · intro yes
    obtain ⟨marked,bound,pick,_,permitted,remaining,solved⟩ := (deficit_exact cap).mp yes
    have small : marked.card ≤ 1 := by omega
    have nonempty : marked.card ≠ 0 := by
      intro empty
      have none : marked = ∅ := Finset.card_eq_zero.mp empty
      have rest : Fintype.card {i // i ∉ marked} = Fintype.card I := by
        rw [Fintype.card_subtype_compl,Fintype.card_coe,empty,Nat.sub_zero]
      have le := Finset.card_le_card (Finset.sdiff_subset (s := required) (t := Finset.univ.image pick))
      change (unreserved required pick).card ≤ required.card at le
      rw [remaining,rest] at le
      omega
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show marked.card = 1 by omega)
    let here : {v // v ∈ ({i} : Finset I)} := ⟨i,Finset.mem_singleton_self _⟩
    let k := pick here
    have image : Finset.univ.image pick = {k} := by
      ext v
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨j,rfl⟩
        exact congrArg pick (Subtype.ext (Finset.mem_singleton.mp j.property))
      · rintro rfl
        exact ⟨here,rfl⟩
    have eq : unreserved required pick = required.erase k := by
      rw [unreserved,image]
      ext v
      simp [and_comm]
    have inDemand : k ∈ required := by
      by_contra missing
      have rest : Fintype.card {v // v ∉ ({i} : Finset I)} = Fintype.card I - 1 := by
        rw [Fintype.card_subtype_compl,Fintype.card_coe,Finset.card_singleton]
      rw [eq,Finset.erase_eq_of_notMem missing,rest] at remaining
      omega
    exact ⟨i,k,inDemand,permitted here,eq ▸ solved⟩
  · rintro ⟨i,k,needed,allowed,tail⟩
    let pick (_ : {v // v ∈ ({i} : Finset I)}) := k
    have image : Finset.univ.image pick = {k} := by
      ext r
      constructor
      · rintro used
        obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp used
        exact Finset.mem_singleton_self _
      · rintro same
        exact Finset.mem_image.mpr ⟨⟨i,Finset.mem_singleton_self _⟩,Finset.mem_univ _,(Finset.mem_singleton.mp same).symm⟩
    have eq : unreserved required pick = required.erase k := by
      rw [unreserved,image]
      ext v
      simp [and_comm]
    apply marks_complete cap (marked := {i})
    refine ⟨pick,fun v w _ => Subtype.ext ((Finset.mem_singleton.mp v.property).trans
      (Finset.mem_singleton.mp w.property).symm),fun v => ?_,?_,eq.symm ▸ tail⟩
    · simpa [pick,Finset.mem_singleton.mp v.property] using allowed
    · rw [eq,Finset.card_erase_of_mem needed,Fintype.card_subtype_compl,Fintype.card_coe,Finset.card_singleton]
      omega

def allocationChoices (opts : I → Bool → Finset K) : Finset (Σ _ : I, K) :=
  Finset.univ.sigma (alternatives opts)

omit [DecidableEq I] in
theorem allocation_choice_count {opts : I → Bool → Finset K}
    (cap : ∀ i b, (opts i b).card ≤ 2) :
    (allocationChoices opts).card ≤ 4 * Fintype.card I := by
  rw [allocationChoices,Finset.card_sigma]
  calc
    ∑ i : I, (alternatives opts i).card ≤ ∑ _i : I, 4 := by
      apply Finset.sum_le_sum
      intro i _
      have size := Finset.card_union_le (opts i false) (opts i true)
      change (alternatives opts i).card ≤ _ at size
      exact size.trans (by have left := cap i false; have right := cap i true; omega)
    _ = 4 * Fintype.card I := by simp [Nat.mul_comm]

omit [DecidableEq I] in
theorem allocation_trials_count {opts : I → Bool → Finset K} (cap : ∀ i b, (opts i b).card ≤ 2) (j : Nat) :
    ((allocationChoices opts).powersetCard j).card ≤ (4 * Fintype.card I).choose j := by
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_choose j (allocation_choice_count cap)

theorem marked_picks_encode {opts : I → Bool → Finset K} {marked : Finset I}
    {pick : {v // v ∈ marked} → K} (offered : ∀ i, pick i ∈ alternatives opts i.val) :
    (Finset.univ.image (fun i : {v // v ∈ marked} => (⟨i.val,pick i⟩ : Σ _ : I, K))) ∈
      (allocationChoices opts).powersetCard marked.card := by
  rw [Finset.mem_powersetCard]
  constructor
  · intro a hit
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,offered i⟩
  · rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_coe]
    exact fun i j eq => Subtype.ext (congrArg Sigma.fst eq)

def padOne (opts : I → Bool → Finset K) (i : I) (k fresh : K) (j : I) (b : Bool) : Finset K :=
  if j = i then {k,fresh} else opts j b

theorem padded_trial_exact {required : Finset K} {opts : I → Bool → Finset K} {i : I} {k fresh : K}
    (size : required.card + 1 = 2 * Fintype.card I) (cap : ∀ j b, (opts j b).card ≤ 2)
    (needed : k ∈ required) (new : fresh ∉ required) :
    Feasible (insert fresh required) (padOne opts i k fresh) ↔
      Feasible (required.erase k) (fun (v : {v // v ∉ ({i} : Finset I)}) => opts v.val) := by
  classical
  have distinct : k ≠ fresh := fun eq => new (eq ▸ needed)
  have pairSize : ({k,fresh} : Finset K).card = 2 := by simp [distinct]
  have rawSize : (insert fresh required).card = 2 * Fintype.card I := by
    rwa [Finset.card_insert_of_notMem new]
  have erasedSize : (required.erase k).card = 2 * Fintype.card {v // v ∉ ({i} : Finset I)} := by
    rw [Finset.card_erase_of_mem needed,Fintype.card_subtype_compl,Fintype.card_coe,Finset.card_singleton]
    omega
  have rawCap (j : I) (b : Bool) : (padOne opts i k fresh j b).card ≤ 2 := by
    by_cases same : j = i
    · simp [padOne,same,pairSize]
    · simpa [padOne,same] using cap j b
  rw [saturation_exact rawSize rawCap, saturation_exact erasedSize (fun v b => cap v.val b)]
  constructor
  · rintro ⟨sign,shape,apart⟩
    refine ⟨fun v => sign v.val,fun v => ?_,fun v _ w _ ne => ?_⟩
    · have off : v.val ≠ i := fun eq => v.property (Finset.mem_singleton.mpr eq)
      have row := shape v.val
      simp only [padOne,ite_eq_right off] at row
      have noPair : Disjoint (padOne opts i k fresh v.val (sign v.val))
          (padOne opts i k fresh i (sign i)) := apart trivial trivial off
      simp only [padOne,ite_eq_right off] at noPair
      refine ⟨row.1,fun s hit => ?_⟩
      have avoids := Finset.disjoint_left.mp noPair hit
      have notOld : s ≠ k := fun eq => avoids (by simp [eq])
      have notNew : s ≠ fresh := fun eq => avoids (by simp [eq])
      exact Finset.mem_erase.mpr ⟨notOld,(Finset.mem_insert.mp (row.2 hit)).resolve_left notNew⟩
    · have offV : v.val ≠ i := fun eq => v.property (Finset.mem_singleton.mpr eq)
      have offW : w.val ≠ i := fun eq => w.property (Finset.mem_singleton.mpr eq)
      have disjoint : Disjoint (padOne opts i k fresh v.val (sign v.val))
          (padOne opts i k fresh w.val (sign w.val)) := apart trivial trivial (fun eq => ne (Subtype.ext eq))
      exact (by simpa only [padOne,ite_eq_right offV,ite_eq_right offW] using disjoint)
  · rintro ⟨sign,shape,apart⟩
    let extended (j : I) := if h : j = i then false else sign ⟨j,fun inSingle => h (Finset.mem_singleton.mp inSingle)⟩
    have chosen (j : I) (off : j ≠ i) :
        padOne opts i k fresh j (extended j) = opts j (sign ⟨j,fun h => off (Finset.mem_singleton.mp h)⟩) := by
      simp [padOne,extended,off]
    have pinned : padOne opts i k fresh i (extended i) = {k,fresh} := by simp [padOne]
    have noClash (j : I) (off : j ≠ i) :
        Disjoint (padOne opts i k fresh j (extended j)) ({k,fresh} : Finset K) := by
      rw [chosen j off,Finset.disjoint_left]
      intro s hit conflict
      obtain ⟨offK,inR⟩ := Finset.mem_erase.mp ((shape ⟨j,_⟩).2 hit)
      rcases Finset.mem_insert.mp conflict with same | tail
      · exact offK same
      · exact new ((Finset.mem_singleton.mp tail) ▸ inR)
    refine ⟨extended,fun j => ?_,fun j _ l _ ne => ?_⟩
    · by_cases same : j = i
      · subst j
        rw [pinned]
        exact ⟨pairSize,Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem (b := fresh) needed,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩⟩
      · rw [chosen j same]
        obtain ⟨count,sub⟩ := shape ⟨j,_⟩
        exact ⟨count,fun s hit => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase (sub hit))⟩
    · change Disjoint (padOne opts i k fresh j (extended j)) (padOne opts i k fresh l (extended l))
      by_cases hj : j = i <;> by_cases hl : l = i
      · exact (ne (hj.trans hl.symm)).elim
      · subst j
        rw [pinned]
        exact (noClash l hl).symm
      · subst l
        rw [pinned]
        exact noClash j hj
      · rw [chosen j hj,chosen l hl]
        exact apart (x := ⟨j,_⟩) (y := ⟨l,_⟩) trivial trivial (fun eq => ne (congrArg Subtype.val eq))

theorem padded_one_deficit_exact {required : Finset K} {opts : I → Bool → Finset K} {fresh : K}
    (size : required.card + 1 = 2 * Fintype.card I) (cap : ∀ j b, (opts j b).card ≤ 2)
    (new : fresh ∉ required) : Feasible required opts ↔ ∃ i k, k ∈ required ∧
      k ∈ alternatives opts i ∧ Feasible (insert fresh required) (padOne opts i k fresh) := by
  rw [one_deficit_exact size cap]
  constructor
  · rintro ⟨i,k,needed,allowed,tail⟩
    exact ⟨i,k,needed,allowed,(padded_trial_exact size cap needed new).mpr tail⟩
  · rintro ⟨i,k,needed,allowed,full⟩
    exact ⟨i,k,needed,allowed,(padded_trial_exact size cap needed new).mp full⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
