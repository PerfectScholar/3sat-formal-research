import ResidualCNFPinHallNative

/-! Pairwise losses among names that can each be reserved for free form equivalence classes. -/
namespace CanonicalResidual.ChoiceCapacity.HallCore

open Finset

section Reserve

variable {I C : Type} [DecidableEq I] [DecidableEq C]

def reserve (t : I → Finset C) (p : Finset C) (i : I) : Finset C := t i \ p

omit [DecidableEq I] in
private theorem neighbors_reserve (t : I → Finset C) (p : Finset C) (s : Finset I) :
    neighbors (reserve t p) s = neighbors t s \ p := by
  ext x
  simp only [neighbors, reserve, mem_sdiff, mem_biUnion]
  constructor
  · rintro ⟨i,hi,hx,hp⟩
    exact ⟨⟨i,hi,hx⟩,hp⟩
  · rintro ⟨⟨i,hi,hx⟩,hp⟩
    exact ⟨i,hi,hx,hp⟩

private theorem shared_count (a b p q : Finset C) :
    ((a ∪ b) \ (p ∪ q)).card + ((a ∩ b) \ (p ∩ q)).card ≤
      (a \ p).card + (b \ q).card := by
  let u := (a ∪ b) \ (p ∪ q)
  let v := (a ∩ b) \ (p ∩ q)
  let x := a \ p
  let y := b \ q
  have unionCut : u ∪ v ⊆ x ∪ y := by
    intro c hc
    simp only [u,v,x,y,mem_union,mem_inter,mem_sdiff] at hc ⊢
    tauto
  have interCut : u ∩ v ⊆ x ∩ y := by
    intro c hc
    simp only [u,v,x,y,mem_union,mem_inter,mem_sdiff] at hc ⊢
    tauto
  change u.card + v.card ≤ x.card + y.card
  have h₁ := card_le_card unionCut
  have h₂ := card_le_card interCut
  have h₃ := card_union_add_card_inter u v
  have h₄ := card_union_add_card_inter x y
  omega

theorem reserve_gap_supermodular (t : I → Finset C) (p q : Finset C) (s r : Finset I) :
    gap (reserve t p) s + gap (reserve t q) r ≤
      gap (reserve t (p ∪ q)) (s ∪ r) + gap (reserve t (p ∩ q)) (s ∩ r) := by
  have subset : neighbors t (s ∩ r) \ (p ∩ q) ⊆
      (neighbors t s ∩ neighbors t r) \ (p ∩ q) := by
    intro c hc
    obtain ⟨inside,free⟩ := mem_sdiff.mp hc
    obtain ⟨i,hi,offered⟩ := mem_biUnion.mp inside
    exact mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨i,(mem_inter.mp hi).1,offered⟩,
        mem_biUnion.mpr ⟨i,(mem_inter.mp hi).2,offered⟩⟩,free⟩
  have shared := shared_count (neighbors t s) (neighbors t r) p q
  have inside := card_le_card subset
  have rows := card_union_add_card_inter s r
  simp only [gap,neighbors_reserve]
  rw [neighbors_union]
  omega

variable {t : I → Finset C} {d : Finset C → Int}

theorem reserve_max_supermodular (exactMax : ∀ p, Maximum (reserve t p) (d p))
    (p q : Finset C) : d p + d q ≤ d (p ∪ q) + d (p ∩ q) := by
  obtain ⟨s,hs⟩ := (exactMax p).2
  obtain ⟨r,hr⟩ := (exactMax q).2
  have h := reserve_gap_supermodular t p q s r
  rw [hs,hr] at h
  exact h.trans (add_le_add ((exactMax (p ∪ q)).1 _) ((exactMax (p ∩ q)).1 _))

omit [DecidableEq I] in
theorem reserve_max_insert (exactMax : ∀ p, Maximum (reserve t p) (d p))
    (p : Finset C) (x : C) : d p ≤ d (insert x p) ∧ d (insert x p) ≤ d p + 1 := by
  have bounds (s : Finset I) :
      gap (reserve t p) s ≤ gap (reserve t (insert x p)) s ∧
        gap (reserve t (insert x p)) s ≤ gap (reserve t p) s + 1 := by
    let a := neighbors t s \ p
    have eraseEq : neighbors t s \ insert x p = a.erase x := by
      ext c
      simp only [a,mem_sdiff,mem_insert,mem_erase]
      tauto
    have smaller := card_le_card (erase_subset x a)
    have larger : a.card ≤ (a.erase x).card + 1 := by
      by_cases hx : x ∈ a
      · rw [card_erase_of_mem hx]
        omega
      · rw [erase_eq_of_notMem hx]
        omega
    simp only [gap,neighbors_reserve,eraseEq]
    change (s.card : Int) - a.card ≤ (s.card : Int) - (a.erase x).card ∧
      (s.card : Int) - (a.erase x).card ≤ (s.card : Int) - a.card + 1
    omega
  obtain ⟨s,hs⟩ := (exactMax p).2
  obtain ⟨r,hr⟩ := (exactMax (insert x p)).2
  constructor
  · rw [← hs]
    exact (bounds s).1.trans ((exactMax (insert x p)).1 s)
  · rw [← hr]
    exact (bounds r).2.trans (add_le_add_left ((exactMax p).1 r) 1)

end Reserve

section PairClasses

variable {C : Type} [DecidableEq C]

def SingleFree (d : Finset C → Int) (p : Finset C) (x : C) : Prop :=
  d (insert x p) = d p

def SameLossClass (d : Finset C → Int) (p : Finset C) (x y : C) : Prop :=
  x = y ∨ d p < d (insert x (insert y p))

theorem pair_loss_at_most_one {d : Finset C → Int}
    (step : ∀ p x, d p ≤ d (insert x p) ∧ d (insert x p) ≤ d p + 1)
    {p : Finset C} {x y : C} (free : SingleFree d p y) :
    d p ≤ d (insert x (insert y p)) ∧ d (insert x (insert y p)) ≤ d p + 1 := by
  have h := step (insert y p) x
  unfold SingleFree at free
  rwa [free] at h

theorem sameLossClass_equivalence {d : Finset C → Int}
    (super : ∀ p q, d p + d q ≤ d (p ∪ q) + d (p ∩ q))
    (step : ∀ p x, d p ≤ d (insert x p) ∧ d (insert x p) ≤ d p + 1)
    (p : Finset C) :
    Equivalence (fun x y : {x // SingleFree d p x} => SameLossClass d p x.val y.val) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro x y h
    rcases h with same | loss
    · exact Or.inl same.symm
    · exact Or.inr (by rwa [insert_comm])
  · intro x y z hxy hyz
    let a := x.val
    let b := y.val
    let c := z.val
    change (a = b ∨ d p < d (insert a (insert b p))) at hxy
    change (b = c ∨ d p < d (insert b (insert c p))) at hyz
    change a = c ∨ d p < d (insert a (insert c p))
    rcases hxy with same | ab
    · rwa [same]
    rcases hyz with same | bc
    · rw [← same]
      exact Or.inr ab
    by_cases coincide : a = c
    · exact Or.inl coincide
    have united : insert a (insert b p) ∪ insert b (insert c p) =
        insert b (insert a (insert c p)) := by
      ext v
      simp only [mem_insert,mem_union]
      tauto
    have intersected : insert a (insert b p) ∩ insert b (insert c p) = insert b p := by
      ext v
      simp only [mem_insert,mem_inter]
      constructor
      · rintro ⟨ha | hb | hp, second⟩
        · rcases second with hb | hc | hp
          · exact Or.inl hb
          · exact (coincide (ha.symm.trans hc)).elim
          · exact Or.inr hp
        · exact Or.inl hb
        · exact Or.inr hp
      · tauto
    have both := super (insert a (insert b p)) (insert b (insert c p))
    have free : d (insert b p) = d p := y.property
    rw [united,intersected,free] at both
    have next := (step (insert a (insert c p)) b).2
    exact Or.inr (by omega)

end PairClasses
end CanonicalResidual.ChoiceCapacity.HallCore

namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open ConflictTransversal.ClassRelaxation (Color)
open ChoiceCapacity.HallCore
open ChoiceCapacity.Transversal.Deficit (measure)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors)

def deficit (p : Problem) : Nat :=
  (measure (encode p) (encode p).1.1.length).getD 0

theorem deficit_max (p : Problem) : Maximum (colors (encode p)) (deficit p : Int) := by
  obtain ⟨d,hit,maximum⟩ := measure_max (encode p)
  simpa only [deficit,hit,Option.getD_some] using maximum

private def namesOnly (f : CNF Nat) (i : Index (f,[])) : Finset Nat :=
  ((rowAt (f,[]) i).map Prod.fst).toFinset

set_option backward.isDefEq.respectTransparency false in
private theorem encoded_gap (f : CNF Nat) (p : List Nat) (s : Finset (Index (f,[]))) :
    gap (colors (encode (f,p))) s = gap (reserve (namesOnly f) p.toFinset) s := by
  let label : Nat ↪ Color := ⟨Sum.inl,Sum.inl_injective⟩
  have row (i : Index (f,[])) :
      colors (encode (f,p)) i = (reserve (namesOnly f) p.toFinset i).map label := by
    ext c
    rw [row_color (p := (f,p))]
    simp only [mem_map, label, Function.Embedding.coeFn_mk, reserve, mem_sdiff, namesOnly,
      List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨v,rfl,hp,b,h⟩
      exact ⟨v,⟨⟨(v,b),h,rfl⟩,hp⟩,rfl⟩
    · rintro ⟨v,⟨⟨⟨w,b⟩,h,hw⟩,hp⟩,rfl⟩
      change w = v at hw
      subst w
      exact ⟨v,rfl,hp,b,h⟩
  have same :
      neighbors (colors (encode (f,p))) s = (neighbors (reserve (namesOnly f) p.toFinset) s).map label := by
    ext c
    simp only [neighbors,mem_biUnion,mem_map,row]
    constructor
    · rintro ⟨i,hi,n,hn,rfl⟩
      exact ⟨n,⟨i,hi,hn⟩,rfl⟩
    · rintro ⟨n,⟨i,hi,hn⟩,rfl⟩
      exact ⟨i,hi,n,hn,rfl⟩
  simp only [gap,same,card_map]

set_option backward.isDefEq.respectTransparency false in
theorem reserved_rows_supermodular (f : CNF Nat) (p q : Finset Nat)
    (s r : Finset (Index (f,[]))) :
    gap (colors (encode (f,p.toList))) s + gap (colors (encode (f,q.toList))) r ≤
      gap (colors (encode (f,(p ∪ q).toList))) (s ∪ r) +
        gap (colors (encode (f,(p ∩ q).toList))) (s ∩ r) := by
  simp only [encoded_gap,toList_toFinset]
  exact reserve_gap_supermodular (namesOnly f) p q s r

noncomputable def reservedDeficit (f : CNF Nat) (p : Finset Nat) : Int := deficit (f,p.toList)

set_option backward.isDefEq.respectTransparency false in
theorem reservedDeficit_max (f : CNF Nat) (p : Finset Nat) :
    Maximum (reserve (namesOnly f) p) (reservedDeficit f p) := by
  obtain ⟨bound,s,hs⟩ := deficit_max (f,p.toList)
  have same r := encoded_gap f p.toList r
  simp only [toList_toFinset] at same
  exact ⟨fun r => (same r).symm.le.trans (bound r),s,(same s).symm.trans hs⟩

set_option backward.isDefEq.respectTransparency false in
theorem reservedDeficit_list (f : CNF Nat) (p : List Nat) :
    reservedDeficit f p.toFinset = (deficit (f,p) : Int) := by
  obtain ⟨bound,s,here⟩ := deficit_max (f,p)
  obtain ⟨otherBound,r,there⟩ := reservedDeficit_max f p.toFinset
  apply le_antisymm
  · rw [← there,← encoded_gap f p r]
    exact bound r
  · rw [← here,encoded_gap f p s]
    exact otherBound s

theorem reservedDeficit_supermodular (f : CNF Nat) (p q : Finset Nat) :
    reservedDeficit f p + reservedDeficit f q ≤ reservedDeficit f (p ∪ q) + reservedDeficit f (p ∩ q) :=
  reserve_max_supermodular (reservedDeficit_max f) p q

theorem reservedDeficit_insert (f : CNF Nat) (p : Finset Nat) (x : Nat) :
    reservedDeficit f p ≤ reservedDeficit f (insert x p) ∧
      reservedDeficit f (insert x p) ≤ reservedDeficit f p + 1 :=
  reserve_max_insert (reservedDeficit_max f) p x

def SingleFreeName (f : CNF Nat) (p : Finset Nat) :=
  {x : Nat // SingleFree (reservedDeficit f) p x}

def sameClass (f : CNF Nat) (p : Finset Nat) (x y : SingleFreeName f p) : Prop :=
  SameLossClass (reservedDeficit f) p x.val y.val

noncomputable instance (f : CNF Nat) (p : Finset Nat) (x y : SingleFreeName f p) :
    Decidable (sameClass f p x y) := by
  unfold sameClass SameLossClass
  infer_instance

theorem sameClass_equivalence (f : CNF Nat) (p : Finset Nat) : Equivalence (sameClass f p) :=
  sameLossClass_equivalence (reservedDeficit_supermodular f) (reservedDeficit_insert f) p

theorem pair_loss_classify (f : CNF Nat) (p : Finset Nat) {x y : SingleFreeName f p}
    (distinct : x.val ≠ y.val) :
    reservedDeficit f (insert x.val (insert y.val p)) =
      reservedDeficit f p + if sameClass f p x y then 1 else 0 := by
  classical
  have bounds := pair_loss_at_most_one (reservedDeficit_insert f) y.property (x := x.val)
  by_cases same : sameClass f p x y
  · rw [ite_eq_left same]
    have loss := same.resolve_left distinct
    omega
  · rw [ite_eq_right same]
    have noLoss : ¬ reservedDeficit f p < reservedDeficit f (insert x.val (insert y.val p)) :=
      fun lt => same (Or.inr lt)
    omega

theorem representative_test (f : CNF Nat) (p : Finset Nat) {x y r : SingleFreeName f p}
    (represents : sameClass f p r y) : sameClass f p x y ↔ sameClass f p x r := by
  let eq := sameClass_equivalence f p
  exact ⟨fun h => eq.trans h (eq.symm represents), fun h => eq.trans h represents⟩

theorem trim_empty_iff_deficit_zero (p : Problem) : trim p = [] ↔ deficit p = 0 := by
  obtain ⟨d,s,upper,here,least,membership⟩ := index_characterization p
  obtain ⟨bound,t,there⟩ := deficit_max p
  have equal : (d : Int) = (deficit p : Int) := by
    have low := bound s
    have high := upper t
    omega
  constructor
  · intro empty
    have noRows : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i seen
      have occurs : rowAt p i ∈ trim p := trim_rows.mpr ⟨i,(membership i).mpr seen,rfl⟩
      simp [empty] at occurs
    rw [noRows] at here
    simp [gap,neighbors] at here
    omega
  · intro zero
    have small := least ∅ (by simp [gap,neighbors]; omega)
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro row occurs
    obtain ⟨i,seen,_⟩ := trim_rows.mp occurs
    exact Finset.notMem_empty i (small ((membership i).mp seen))

theorem distinct_classes_extend (f : CNF Nat) (p : Finset Nat)
    {x y : SingleFreeName f p} (start : reservedDeficit f p = 0)
    (separate : ¬ sameClass f p x y) (a : Nat → Bool) :
    ∃ b : Nat → Bool, f.eval b = true ∧ b x.val = a x.val ∧ b y.val = a y.val ∧
      ∀ v ∈ p, b v = a v := by
  have distinct : x.val ≠ y.val := fun h => separate (Or.inl h)
  let scope := insert x.val (insert y.val p)
  have zero : reservedDeficit f scope = 0 := by
    simpa only [scope,ite_eq_right separate,start,add_zero] using
      pair_loss_classify f p distinct
  have empty : trim (f,scope.toList) = [] := by
    apply (trim_empty_iff_deficit_zero _).mpr
    change (deficit (f,scope.toList) : Int) = 0 at zero
    exact_mod_cast zero
  obtain ⟨b,agrees,sat⟩ := (trim_projection (f,scope.toList) a).mp (by simp [empty])
  have keep (v : Nat) (hv : v ∈ scope) : b v = a v := by
    apply agrees
    exact List.mem_append_left _ (mem_toList.mpr hv)
  exact ⟨b,sat,keep _ (by simp [scope]),keep _ (by simp [scope]),
    fun v hv => keep v (by simp [scope,hv])⟩

#print axioms reserve_gap_supermodular
#print axioms reserve_max_insert
#print axioms reservedDeficit_supermodular
#print axioms sameClass_equivalence
#print axioms pair_loss_classify
#print axioms representative_test
#print axioms distinct_classes_extend

end CanonicalResidual.CNFPinHall
