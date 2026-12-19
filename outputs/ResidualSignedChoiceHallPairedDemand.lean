import ResidualSignedChoiceHallMandatorySlots
import Mathlib.Data.Finset.Card

/-! Only the variables that cover two required slots outside a matching need be reserved. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]

def Feasible (required : Finset K) (opts : I → Bool → Finset K) : Prop :=
  ∃ sign : I → Bool, ∃ pick : I → K, Function.Injective pick ∧
    (∀ i,pick i ∈ opts i (sign i)) ∧ Covers required (fun i => opts i (sign i))

def pairedSlots (opts : I → Bool → Finset K) (chosen : Finset I) (sign : I → Bool) : Finset K :=
  chosen.biUnion (fun i => opts i (sign i))

def PairPlan (required : Finset K) (opts : I → Bool → Finset K) (chosen : Finset I) (sign : I → Bool) : Prop :=
  (∀ i ∈ chosen,(opts i (sign i)).card = 2 ∧ opts i (sign i) ⊆ required) ∧
    (chosen : Set I).PairwiseDisjoint (fun i => opts i (sign i))

def remainingMenus (opts : I → Bool → Finset K) (chosen : Finset I) (sign : I → Bool)
    (i : {v // v ∉ chosen}) : Finset K := alternatives opts i.val \ pairedSlots opts chosen sign

def pairedCompletion (required : Finset K) (opts : I → Bool → Finset K) : Prop :=
  ∃ chosen : Finset I, ∃ sign : I → Bool, PairPlan required opts chosen sign ∧
    matchesRequired (required \ pairedSlots opts chosen sign) (remainingMenus opts chosen sign)

def filledSet (required : Finset K) (pick : I → K) : Finset K := required ∩ Finset.univ.image pick

theorem take_unused {required : Finset K} {menu : I → Finset K} {pick : I → K}
    (distinct : Function.Injective pick) (ok : ∀ i,pick i ∈ menu i)
    {i : I} {k : K} (demanded : k ∈ required) (atMenu : k ∈ menu i) (unused : ∀ j,pick j ≠ k)
    (outside : pick i ∉ required) :
    let moved := Function.update pick i k
    Function.Injective moved ∧ (∀ j,moved j ∈ menu j) ∧
      filledSet required pick ⊂ filledSet required moved := by
  let moved := Function.update pick i k
  have newI : moved i = k := Function.update_self i k pick
  have prior (j : I) (ne : j ≠ i) : moved j = pick j := Function.update_of_ne ne k pick
  have kept : filledSet required pick ⊆ filledSet required moved := by
    intro r had
    obtain ⟨there,has⟩ := Finset.mem_inter.mp had
    obtain ⟨j,_,same⟩ := Finset.mem_image.mp has
    have ne : j ≠ i := fun eq => outside ((eq ▸ same).symm ▸ there)
    exact Finset.mem_inter.mpr ⟨there,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(prior j ne).trans same⟩⟩
  have gain : k ∈ filledSet required moved := Finset.mem_inter.mpr
    ⟨demanded,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,newI⟩⟩
  have fresh : k ∉ filledSet required pick := fun old => by
    obtain ⟨j,_,same⟩ := Finset.mem_image.mp (Finset.mem_inter.mp old).2
    exact unused j same
  refine ⟨?_,?_,Finset.ssubset_iff_subset_ne.mpr ⟨kept,fun same => fresh (same.symm ▸ gain)⟩⟩
  · intro j l same
    by_cases first : j = i
    · subst j
      by_contra ne
      exact unused l ((prior l (Ne.symm ne)).symm.trans (same.symm.trans newI))
    · by_cases second : l = i
      · subst l
        exact (unused j ((prior j first).symm.trans (same.trans newI))).elim
      · exact distinct ((prior j first).symm.trans (same.trans (prior l second)))
  · intro j
    change moved j ∈ menu j
    by_cases same : j = i
    · subst j; rwa [newI]
    · rw [prior j same]
      exact ok j

theorem choose_most_required {required : Finset K} {menu : I → Finset K}
    (existsPick : ∃ pick : I → K, Function.Injective pick ∧ ∀ i,pick i ∈ menu i) :
    ∃ pick : I → K, Function.Injective pick ∧ (∀ i,pick i ∈ menu i) ∧
      ∀ k ∈ required, (∀ j,pick j ≠ k) → ∀ i,k ∈ menu i → pick i ∈ required := by
  classical
  obtain ⟨initial,unique,legal⟩ := existsPick
  let possible (n : Nat) := ∃ pick : I → K, (filledSet required pick).card = n ∧
    Function.Injective pick ∧ ∀ i,pick i ∈ menu i
  have start : possible (filledSet required initial).card := ⟨initial,rfl,unique,legal⟩
  obtain ⟨pick,count,distinct,ok⟩ := Nat.findGreatest_spec (Finset.card_le_card (Finset.inter_subset_left)) start
  refine ⟨pick,distinct,ok,fun k demanded unused i offered => ?_⟩
  by_contra outside
  obtain ⟨inj,works,better⟩ := take_unused distinct ok demanded offered unused outside
  let moved := Function.update pick i k
  have grows := Finset.card_lt_card better
  have bound := Nat.le_findGreatest (Finset.card_le_card (Finset.inter_subset_left (s₁ := required)
    (s₂ := Finset.univ.image moved))) (show possible (filledSet required moved).card from ⟨moved,rfl,inj,works⟩)
  change (filledSet required pick).card < (filledSet required moved).card at grows
  change (filledSet required moved).card ≤ Nat.findGreatest possible required.card at bound
  rw [count] at grows
  omega

theorem find_pairs {required : Finset K} {opts : I → Bool → Finset K}
    (short : ∀ i s,(opts i s).card ≤ 2) (solved : Feasible required opts) : pairedCompletion required opts := by
  classical
  obtain ⟨sign,pick,injective,offered,hasCoverage⟩ := solved
  obtain ⟨hit,distinct,valid,keeps⟩ := choose_most_required (required := required) ⟨pick,injective,offered⟩
  let missing := required \ Finset.univ.image hit
  have unused (k : {v // v ∈ missing}) (i : I) : hit i ≠ k.val :=
    fun eq => (Finset.mem_sdiff.mp k.property).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩)
  have catchSlot (k : {v // v ∈ missing}) : ∃ i,k.val ∈ opts i (sign i) :=
    hasCoverage _ (Finset.mem_sdiff.mp k.property).1
  choose witness carries using catchSlot
  have usedDemand (k : {v // v ∈ missing}) : hit (witness k) ∈ required :=
    keeps _ (Finset.mem_sdiff.mp k.property).1 (unused k) _ (carries k)
  have asPair (k : {v // v ∈ missing}) : opts (witness k) (sign (witness k)) = {k.val,hit (witness k)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨carries k,Finset.singleton_subset_iff.mpr (valid _)⟩
    · rw [Finset.card_insert_of_notMem (fun h => unused k _ (Finset.mem_singleton.mp h).symm),Finset.card_singleton]
      exact short _ _
  let domain := (Finset.univ : Finset (↥missing)).image witness
  let paid := pairedSlots opts domain sign
  have reachesWitness (k : {v // v ∈ missing}) : witness k ∈ domain := Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have removed (k : {v // v ∈ missing}) : k.val ∈ paid := Finset.mem_biUnion.mpr ⟨_,reachesWitness k,carries k⟩
  have every (i : {v // v ∉ domain}) : hit i.val ∉ paid := by
    intro spent
    obtain ⟨j,active,collide⟩ := Finset.mem_biUnion.mp spent
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp active
    rw [asPair] at collide
    rcases Finset.mem_insert.mp collide with missed | old
    · exact unused k _ missed
    · exact i.property ((distinct (Finset.mem_singleton.mp old)).symm ▸ reachesWitness k)
  have shape : PairPlan required opts domain sign := by
    constructor
    · intro i used
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp used
      rw [asPair]
      exact ⟨by rw [Finset.card_insert_of_notMem (fun h => unused k _ (Finset.mem_singleton.mp h).symm),
        Finset.card_singleton],Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp k.property).1,
          Finset.singleton_subset_iff.mpr (usedDemand k)⟩⟩
    · intro i hi j hj diff
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
      change Disjoint (opts (witness k) (sign (witness k))) (opts (witness l) (sign (witness l)))
      rw [asPair,asPair,Finset.disjoint_left]
      intro w first second
      rcases Finset.mem_insert.mp first with rfl | chosen
      · rcases Finset.mem_insert.mp second with same | taken
        · exact diff (congrArg witness (Subtype.ext same))
        · exact unused k _ (Finset.mem_singleton.mp taken).symm
      · have eq := Finset.mem_singleton.mp chosen
        rcases Finset.mem_insert.mp second with missing | taken
        · exact unused l _ (eq.symm.trans missing)
        · exact diff (distinct (eq.symm.trans (Finset.mem_singleton.mp taken)))
  refine ⟨domain,sign,shape,fun i => hit i.val,fun x y same => Subtype.ext (distinct same),fun i => ?_,fun k still => ?_⟩
  · have choose : hit i.val ∈ alternatives opts i.val := by
      have legal := valid i.val
      cases h : sign i.val
      · exact Finset.mem_union.mpr (Or.inl (by simpa [h] using legal))
      · exact Finset.mem_union.mpr (Or.inr (by simpa [h] using legal))
    exact Finset.mem_sdiff.mpr ⟨choose,every i⟩
  · obtain ⟨demand,notRemoved⟩ := Finset.mem_sdiff.mp still
    have hitSome : k ∈ Finset.univ.image hit := by
      by_contra missed
      exact notRemoved (removed ⟨k,Finset.mem_sdiff.mpr ⟨demand,missed⟩⟩)
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp hitSome
    have keep : i ∉ domain := fun bad => notRemoved (Finset.mem_biUnion.mpr ⟨i,bad,same ▸ valid i⟩)
    exact ⟨⟨i,keep⟩,same⟩

omit [Fintype I] in
theorem pairs_suffice {required : Finset K} {opts : I → Bool → Finset K}
    (completion : pairedCompletion required opts) : Feasible required opts := by
  classical
  obtain ⟨chosen,sign,⟨proper,separate⟩,pick,inj,allowed,filled⟩ := completion
  let paid := pairedSlots opts chosen sign
  have baseSelect (i : {v // v ∈ chosen}) : ∃ k,k ∈ opts i.val (sign i.val) :=
    Finset.card_pos.mp (by rw [(proper i.val i.property).1]; decide)
  choose reserve legal using baseSelect
  let value (i : I) := if h : i ∈ chosen then reserve ⟨i,h⟩ else pick ⟨i,h⟩
  let finish (i : I) := if i ∈ chosen then sign i else decide (value i ∈ opts i true)
  have goes (i : I) (yes : i ∈ chosen) : reserve ⟨i,yes⟩ ∈ paid :=
    Finset.mem_biUnion.mpr ⟨i,yes,legal ⟨i,yes⟩⟩
  have stays (i : I) (no : i ∉ chosen) : pick ⟨i,no⟩ ∉ paid := (Finset.mem_sdiff.mp (allowed ⟨i,no⟩)).2
  have distinct : Function.Injective value := by
    intro i j same
    by_cases hi : i ∈ chosen <;> by_cases hj : j ∈ chosen
    · by_contra diff
      have discl := Finset.disjoint_left.mp (separate hi hj diff)
      have eq : reserve ⟨i,hi⟩ = reserve ⟨j,hj⟩ := by simpa [value,hi,hj] using same
      exact discl (legal ⟨i,hi⟩) (eq.symm ▸ legal ⟨j,hj⟩)
    · have eq : reserve ⟨i,hi⟩ = pick ⟨j,hj⟩ := by simpa [value,hi,hj] using same
      exact (stays j hj (eq ▸ goes i hi)).elim
    · have eq : pick ⟨i,hi⟩ = reserve ⟨j,hj⟩ := by simpa [value,hi,hj] using same
      exact (stays i hi (eq.symm ▸ goes j hj)).elim
    · have eq : pick ⟨i,hi⟩ = pick ⟨j,hj⟩ := by simpa [value,hi,hj] using same
      exact congrArg Subtype.val (inj eq)
  have offered (i : I) : value i ∈ opts i (finish i) := by
    by_cases yes : i ∈ chosen
    · simpa [value,finish,yes] using legal ⟨i,yes⟩
    · have listed : value i ∈ alternatives opts i := by
        simpa [value,yes] using (Finset.mem_sdiff.mp (allowed ⟨i,yes⟩)).1
      by_cases high : value i ∈ opts i true
      · simp [finish,yes,high]
      · have low := (Finset.mem_union.mp listed).resolve_right high
        simpa [finish,yes,high] using low
  refine ⟨finish,value,distinct,offered,fun k needed => ?_⟩
  by_cases already : k ∈ paid
  · obtain ⟨i,selected,contains⟩ := Finset.mem_biUnion.mp already
    exact ⟨i,by simpa [finish,selected] using contains⟩
  · obtain ⟨i,hit⟩ := filled k (Finset.mem_sdiff.mpr ⟨needed,already⟩)
    have same : value i.val = k := (dite_eq_right i.property).trans hit
    exact ⟨i.val,same ▸ offered i.val⟩

theorem paired_completion_exact {required : Finset K} {opts : I → Bool → Finset K}
    (short : ∀ i s,(opts i s).card ≤ 2) : Feasible required opts ↔ pairedCompletion required opts :=
  ⟨find_pairs short,pairs_suffice⟩

omit [Fintype I] [DecidableEq I] in
theorem pair_slots_exact_count {required : Finset K} {opts : I → Bool → Finset K}
    {chosen : Finset I} {sign : I → Bool} (valid : PairPlan required opts chosen sign) :
    (pairedSlots opts chosen sign).card = 2*chosen.card ∧ pairedSlots opts chosen sign ⊆ required := by
  constructor
  · rw [pairedSlots,Finset.card_biUnion valid.2]
    calc
      ∑ i ∈ chosen,(opts i (sign i)).card = ∑ _i ∈ chosen,2 := Finset.sum_congr rfl (fun i used => (valid.1 i used).1)
      _ = 2 * chosen.card := by simp [Nat.mul_comm]
  · intro k hit
    obtain ⟨i,used,edge⟩ := Finset.mem_biUnion.mp hit
    exact (valid.1 i used).2 edge

theorem pair_count_bounds {required : Finset K} {opts : I → Bool → Finset K}
    {chosen : Finset I} {sign : I → Bool} (valid : PairPlan required opts chosen sign)
    (rest : matchesRequired (required \ pairedSlots opts chosen sign) (remainingMenus opts chosen sign)) :
    required.card - Fintype.card I ≤ chosen.card ∧ 2*chosen.card ≤ required.card := by
  obtain ⟨size,inside⟩ := pair_slots_exact_count valid
  obtain ⟨pick,_,_,covers⟩ := rest
  have need : required \ pairedSlots opts chosen sign ⊆ Finset.univ.image pick := by
    intro k live
    obtain ⟨i,eq⟩ := covers k live
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  have maxRest : (required \ pairedSlots opts chosen sign).card ≤ Fintype.card {i // i ∉ chosen} :=
    (Finset.card_le_card need).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have restVar : Fintype.card {i // i ∉ chosen} = Fintype.card I - chosen.card := by
    rw [Fintype.card_subtype_compl]
    rw [Fintype.card_coe]
  rw [restVar,Finset.card_sdiff_of_subset inside,size] at maxRest
  have room : 2*chosen.card ≤ required.card := size ▸ Finset.card_le_card inside
  have vars := Finset.card_le_univ chosen
  exact ⟨by omega,room⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient
