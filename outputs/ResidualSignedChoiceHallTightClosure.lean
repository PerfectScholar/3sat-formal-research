import ResidualSignedChoiceHallDeficitComponents

/-! A complete ordinary allocation identifies all saturated Hall sets by reachability. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure

open DeficitComponents (support mem_support support_union)
open Relation

variable {I K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]

def Tight (opts : I → Bool → Finset K) (part : Finset I) : Prop := (support opts part).card = part.card

def arc (opts : I → Bool → Finset K) (pick : I → K) (i j : I) : Prop := pick j ∈ alternatives opts i

def escape (opts : I → Bool → Finset K) (pick : I → K) (i : I) : Prop :=
  ∃ k ∈ alternatives opts i, ∀ j, pick j ≠ k

noncomputable def closed (opts : I → Bool → Finset K) (pick : I → K) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ¬ ∃ j, ReflTransGen (arc opts pick) i j ∧ escape opts pick j)

def reduceOptions (opts : I → Bool → Finset K) (part : Finset I) (i : {v // v ∉ part}) (b : Bool) : Finset K :=
  opts i.val b \ support opts part

omit [Fintype I] [DecidableEq I] in
private theorem follows_sign {opts : I → Bool → Finset K} {i : I} {b : Bool} {k : K}
    (legal : k ∈ opts i b) : k ∈ alternatives opts i := by
  cases b
  · exact Finset.mem_union.mpr (Or.inl legal)
  · exact Finset.mem_union.mpr (Or.inr legal)

omit [Fintype I] [DecidableEq I] in
theorem tight_taken {opts : I → Bool → Finset K} {pick : I → K} {part : Finset I}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i)
    (tight : Tight opts part) : part.image pick = support opts part := by
  apply Finset.eq_of_subset_of_card_le
  · intro k occupied
    obtain ⟨i,there,rfl⟩ := Finset.mem_image.mp occupied
    exact Finset.mem_biUnion.mpr ⟨i,there,legal i⟩
  · rw [Finset.card_image_of_injective _ unique]
    exact tight.le

omit [Fintype I] in
theorem contract_exact {opts : I → Bool → Finset K} {pick : I → K} {part : Finset I}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i)
    (tight : Tight opts part) (required : Finset K) :
    Feasible required opts ↔ Feasible (required \ support opts part) (reduceOptions opts part) := by
  classical
  constructor
  · rintro ⟨sgn,owner,one,offered,covered⟩
    have occupied := tight_taken one (fun i => follows_sign (offered i)) tight
    refine ⟨fun i => sgn i.val,fun i => owner i.val,fun i j eq => Subtype.ext (one eq),fun i => ?_,fun k needs => ?_⟩
    · refine Finset.mem_sdiff.mpr ⟨offered i.val,fun used => ?_⟩
      rw [← occupied] at used
      obtain ⟨j,inPart,same⟩ := Finset.mem_image.mp used
      exact i.property (one same ▸ inPart)
    · obtain ⟨demanded,stillNeeded⟩ := Finset.mem_sdiff.mp needs
      obtain ⟨i,hit⟩ := covered k demanded
      have stays : i ∉ part := fun h => stillNeeded (mem_support.mpr ⟨i,h,sgn i,hit⟩)
      exact ⟨⟨i,stays⟩,Finset.mem_sdiff.mpr ⟨hit,stillNeeded⟩⟩
  · rintro ⟨sgn,owner,one,offered,covered⟩
    have allLocal := tight_taken unique legal tight
    let selected (i : I) := decide (pick i ∈ opts i true)
    have compatible (i : I) : pick i ∈ opts i (selected i) := by
      by_cases hi : pick i ∈ opts i true
      · simp [selected,hi]
      · have lo := (Finset.mem_union.mp (legal i)).resolve_right hi
        simpa [selected,hi] using lo
    let sign (i : I) := if h : i ∈ part then selected i else sgn ⟨i,h⟩
    let value (i : I) := if h : i ∈ part then pick i else owner ⟨i,h⟩
    have distinct (i : I) (hi : i ∈ part) (j : {v // v ∉ part}) : pick i ≠ owner j := by
      intro same
      have occupied : pick i ∈ support opts part := mem_support.mpr ⟨i,hi,selected i,compatible i⟩
      exact (Finset.mem_sdiff.mp (offered j)).2 (same ▸ occupied)
    refine ⟨sign,value,?_,fun i => ?_,fun k needed => ?_⟩
    · intro i j same
      by_cases hi : i ∈ part <;> by_cases hj : j ∈ part
      · exact unique (by simpa only [value,dite_eq_left hi,dite_eq_left hj] using same)
      · exact (distinct i hi ⟨j,hj⟩ (by simpa only [value,dite_eq_left hi,dite_eq_right hj] using same)).elim
      · exact (distinct j hj ⟨i,hi⟩ (by simpa only [value,dite_eq_right hi,dite_eq_left hj] using same.symm)).elim
      · exact congrArg Subtype.val (one (by simpa only [value,dite_eq_right hi,dite_eq_right hj] using same))
    · by_cases hi : i ∈ part
      · simpa [value,sign,hi] using compatible i
      · simpa [value,sign,hi] using (Finset.mem_sdiff.mp (offered ⟨i,hi⟩)).1
    · by_cases paid : k ∈ support opts part
      · rw [← allLocal] at paid
        obtain ⟨i,inPart,same⟩ := Finset.mem_image.mp paid
        exact ⟨i,by simpa [sign,inPart,same] using compatible i⟩
      · obtain ⟨i,hit⟩ := covered k (Finset.mem_sdiff.mpr ⟨needed,paid⟩)
        exact ⟨i.val,by simpa [sign,i.property] using (Finset.mem_sdiff.mp hit).1⟩

omit [DecidableEq I] in
theorem mem_closed {opts : I → Bool → Finset K} {pick : I → K} {i : I} :
    i ∈ closed opts pick ↔ ¬ ∃ j, ReflTransGen (arc opts pick) i j ∧ escape opts pick j := by
  classical
  simp [closed]

omit [DecidableEq I] in
theorem closed_tight (opts : I → Bool → Finset K) {pick : I → K}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i) : Tight opts (closed opts pick) := by
  classical
  let inside := closed opts pick
  have eq : inside.image pick = support opts inside := by
    ext k
    constructor
    · intro assigned
      obtain ⟨i,kept,rfl⟩ := Finset.mem_image.mp assigned
      exact Finset.mem_biUnion.mpr ⟨i,kept,legal i⟩
    · intro touched
      obtain ⟨i,kept,hit⟩ := Finset.mem_biUnion.mp touched
      have noPath := mem_closed.mp (show i ∈ closed opts pick from kept)
      have assigned : ∃ j, pick j = k := by
        by_contra unused
        exact noPath ⟨i,.refl,k,hit,fun j eq => unused ⟨j,eq⟩⟩
      obtain ⟨j,same⟩ := assigned
      have link : arc opts pick i j := by
        change pick j ∈ alternatives opts i
        rwa [same]
      have must : j ∈ inside := mem_closed.mpr (fun ⟨l,path,free⟩ => noPath ⟨l,ReflTransGen.head link path,free⟩)
      exact Finset.mem_image.mpr ⟨j,must,same⟩
  change (support opts inside).card = inside.card
  rw [← eq,Finset.card_image_of_injective _ unique]

omit [DecidableEq I] in
theorem tight_subset_closed {opts : I → Bool → Finset K} {pick : I → K} {part : Finset I}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i)
    (tight : Tight opts part) : part ⊆ closed opts pick := by
  have occupied := tight_taken unique legal tight
  have every {j : I} (here : j ∈ part) {w : K} (used : w ∈ alternatives opts j) : w ∈ part.image pick :=
    occupied.symm ▸ Finset.mem_biUnion.mpr ⟨j,here,used⟩
  intro i inside
  apply mem_closed.mpr
  have propagate {j} (path : ReflTransGen (arc opts pick) i j) : j ∈ part := by
    induction path with
    | refl => exact inside
    | tail _ next ih =>
      obtain ⟨v,present,eq⟩ := Finset.mem_image.mp (every ih next)
      exact unique eq ▸ present
  rintro ⟨j,path,k,inMenu,free⟩
  obtain ⟨v,_,eq⟩ := Finset.mem_image.mp (every (propagate path) inMenu)
  exact free v eq

theorem closure_contract (opts : I → Bool → Finset K) {pick : I → K}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i) (required : Finset K) :
    Feasible required opts ↔ Feasible (required \ support opts (closed opts pick)) (reduceOptions opts (closed opts pick)) :=
  contract_exact unique legal (closed_tight opts unique legal) required

theorem no_tight_residue (opts : I → Bool → Finset K) {pick : I → K}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i)
    {part : Finset {v // v ∉ closed opts pick}} (tight : Tight (reduceOptions opts (closed opts pick)) part) : part = ∅ := by
  classical
  let root := closed opts pick
  let extra := part.image Subtype.val
  have recompute : support (reduceOptions opts root) part = support opts extra \ support opts root := by
    ext k
    rw [mem_support,Finset.mem_sdiff]
    constructor
    · rintro ⟨i,active,b,yes⟩
      obtain ⟨hit,fresh⟩ := Finset.mem_sdiff.mp yes
      exact ⟨mem_support.mpr ⟨i.val,Finset.mem_image.mpr ⟨i,active,rfl⟩,b,hit⟩,fresh⟩
    · rintro ⟨offered,fresh⟩
      obtain ⟨i,active,b,hit⟩ := mem_support.mp offered
      obtain ⟨j,used,rfl⟩ := Finset.mem_image.mp active
      exact ⟨j,used,b,Finset.mem_sdiff.mpr ⟨hit,fresh⟩⟩
  have varsApart : Disjoint root extra := by
    apply Finset.disjoint_left.mpr
    intro i used inExtra
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp inExtra
    exact j.property used
  have rowsApart : Disjoint (support opts root) (support (reduceOptions opts root) part) := by
    rw [recompute]
    exact Finset.disjoint_left.mpr (fun _ a b => (Finset.mem_sdiff.mp b).2 a)
  have unions : support opts (root ∪ extra) = support opts root ∪ support (reduceOptions opts root) part := by
    rw [support_union,recompute,Finset.union_sdiff_self_eq_union]
  have rootTight := closed_tight opts unique legal
  have larger : Tight opts (root ∪ extra) := by
    change (support opts (root ∪ extra)).card = (root ∪ extra).card
    rw [unions,Finset.card_union_of_disjoint rowsApart,Finset.card_union_of_disjoint varsApart]
    rw [show (support opts root).card = root.card from rootTight,show (support (reduceOptions opts root) part).card = part.card from tight,
      show extra.card = part.card from Finset.card_image_of_injective _ Subtype.val_injective]
  have maximal := tight_subset_closed unique legal larger
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i present
  exact i.property (maximal (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,present,rfl⟩)))

def essential (opts : I → Bool → Finset K) (k : K) : Prop :=
  ¬ ∃ pick : I → K, Function.Injective pick ∧ ∀ i, pick i ∈ (alternatives opts i).erase k

omit [DecidableEq I] in
theorem essential_exact {opts : I → Bool → Finset K} {pick : I → K} {k : K}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i) :
    essential opts k ↔ k ∈ support opts (closed opts pick) := by
  classical
  constructor
  · intro fails
    have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective (alternatives opts)).mpr ⟨pick,unique,legal⟩
    have tooSmall := not_forall.mp (fun h => fails
      ((Finset.all_card_le_biUnion_card_iff_exists_injective (fun i => (alternatives opts i).erase k)).mp h))
    obtain ⟨part,missing⟩ := tooSmall
    have eraseUnion : part.biUnion (fun i => (alternatives opts i).erase k) = (support opts part).erase k := by
      ext x
      simp only [support,Finset.mem_biUnion,Finset.mem_erase]
      exact ⟨fun ⟨i,used,ne,hit⟩ => ⟨ne,i,used,hit⟩,fun ⟨ne,i,used,hit⟩ => ⟨i,used,ne,hit⟩⟩
    rw [eraseUnion] at missing
    have count : part.card ≤ (support opts part).card := hall part
    have there : k ∈ support opts part := by
      by_contra absent
      rw [Finset.erase_eq_of_notMem absent] at missing
      exact missing count
    rw [Finset.card_erase_of_mem there] at missing
    have tight : Tight opts part := by unfold Tight; omega
    obtain ⟨i,used,b,hit⟩ := mem_support.mp there
    exact mem_support.mpr ⟨i,tight_subset_closed unique legal tight used,b,hit⟩
  · rintro there ⟨other,one,offered⟩
    have filled := tight_taken one (fun i => Finset.mem_of_mem_erase (offered i)) (closed_tight opts unique legal)
    rw [← filled] at there
    obtain ⟨i,_,same⟩ := Finset.mem_image.mp there
    exact (Finset.mem_erase.mp (offered i)).1 same

theorem closed_by_essential {opts : I → Bool → Finset K} {pick : I → K} {i : I}
    (unique : Function.Injective pick) (legal : ∀ i, pick i ∈ alternatives opts i) :
    i ∈ closed opts pick ↔ ∀ k ∈ alternatives opts i, essential opts k := by
  constructor
  · intro inPart k offered
    exact (essential_exact unique legal).mpr (Finset.mem_biUnion.mpr ⟨i,inPart,offered⟩)
  · intro all
    have hit := (essential_exact unique legal).mp (all _ (legal i))
    rw [← tight_taken unique legal (closed_tight opts unique legal)] at hit
    obtain ⟨j,placed,eq⟩ := Finset.mem_image.mp hit
    exact unique eq ▸ placed

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.TightClosure
