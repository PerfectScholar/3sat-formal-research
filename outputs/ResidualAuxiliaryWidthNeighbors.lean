import ResidualProjectionWidthNeighbors
import Mathlib.Data.Finset.Prod

/-! In width three, auxiliary tails of length at most two limit the number of accepting neighbors. -/
namespace CanonicalResidual.AuxiliaryProjection

open Cslib.Logic.PL

def ExtendsOff (aux : Finset Nat) (a b : Nat → Bool) : Prop := ∀ v ∉ aux, b v = a v

def Feasible (aux : Finset Nat) (f : Key) (a : Nat → Bool) : Prop :=
  ∃ b, ExtendsOff aux a b ∧ Holds b f

private def tail (aux : Finset Nat) (r : Row) : Row := r.filter fun l => l.1 ∈ aux

private def active (aux : Finset Nat) (a : Nat → Bool) (r : Row) : Prop :=
  ∀ l ∈ r, l.1 ∉ aux → a l.1 ≠ l.2

private theorem tail_short {aux : Finset Nat} {r : Row} {l : Literal Nat}
    (width : r.card ≤ 3) (used : l ∈ r) (off : l.1 ∉ aux) : (tail aux r).card ≤ 2 := by
  have proper : tail aux r ⊂ r := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun same => ?_⟩
    have kept : l ∈ tail aux r := same.symm ▸ used
    exact off (Finset.mem_filter.mp kept).2
  have less := Finset.card_lt_card proper
  omega

private theorem short_tails_bound (aux : Finset Nat) (tails : Finset Row)
    (short : ∀ r ∈ tails, r.card ≤ 2)
    (uses : ∀ r ∈ tails, ∀ l ∈ r, l.1 ∈ aux) : tails.card ≤ 1 + 2*aux.card + (2*aux.card)^2 := by
  let pool : Finset (Literal Nat) := aux ×ˢ (Finset.univ : Finset Bool)
  let singles := pool.image (fun l => ({l} : Row))
  let doubles := (pool ×ˢ pool).image (fun pair => ({pair.1,pair.2} : Row))
  have included : tails ⊆ insert ∅ (singles ∪ doubles) := by
    intro r listed
    have here (l : Literal Nat) (lit : l ∈ r) : l ∈ pool :=
      Finset.mem_product.mpr ⟨uses r listed l lit,Finset.mem_univ _⟩
    have cap := short r listed
    by_cases zero : r.card = 0
    · obtain rfl := Finset.card_eq_zero.mp zero
      exact Finset.mem_insert_self _ _
    by_cases one : r.card = 1
    · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp one
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,here x (by simp),rfl⟩))
    obtain ⟨x,y,_,rfl⟩ := Finset.card_eq_two.mp (show r.card = 2 by omega)
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_product.mpr ⟨here x (by simp),here y (by simp)⟩,rfl⟩))
  have poolCard : pool.card = 2*aux.card := by simp [pool,Nat.mul_comm]
  have singleCard : singles.card ≤ pool.card := Finset.card_image_le
  have doubleCard : doubles.card ≤ pool.card^2 := by
    exact Finset.card_image_le.trans (by simp [Finset.card_product,pow_two])
  calc
    _ ≤ (insert ∅ (singles ∪ doubles)).card := Finset.card_le_card included
    _ ≤ (singles ∪ doubles).card + 1 := Finset.card_insert_le _ _
    _ ≤ singles.card + doubles.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ _ := by rw [← poolCard]; omega

theorem accepting_neighbors_aux_bound (f : Key) (aux boundary : Finset Nat) (a : Nat → Bool)
    (disjoint : Disjoint boundary aux) (width : ∀ r ∈ f, r.card ≤ 3)
    (rejected : ¬ Feasible aux f a)
    (neighbors : ∀ v ∈ boundary, Feasible aux f (LocalWitnessRepair.overwrite a v (!(a v)))) :
    boundary.card ≤ 3 * (1 + 2*aux.card + (2*aux.card)^2) := by
  classical
  let relevant := f.filter (active aux a)
  let tails := relevant.image (tail aux)
  have hasSource (t : Row) (ht : t ∈ tails) : ∃ r ∈ relevant, tail aux r = t := Finset.mem_image.mp ht
  let rep (t : Row) : Row := if ht : t ∈ tails then (hasSource t ht).choose else ∅
  have rep_ok (t : Row) (ht : t ∈ tails) : rep t ∈ relevant ∧ tail aux (rep t) = t := by
    simpa only [rep,dite_eq_left ht] using (hasSource t ht).choose_spec
  let reps := tails.image rep
  have source {r : Row} (hr : r ∈ reps) : r ∈ f := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp (rep_ok t ht).1).1
  have noRep : ¬ Feasible aux reps a := by
    rintro ⟨w,ext,model⟩
    apply rejected
    refine ⟨w,ext,?_⟩
    intro r hr
    by_cases used : active aux a r
    · have belongs : r ∈ relevant := Finset.mem_filter.mpr ⟨hr,used⟩
      have ht : tail aux r ∈ tails := Finset.mem_image.mpr ⟨r,belongs,rfl⟩
      have picked := rep_ok (tail aux r) ht
      obtain ⟨l,hl,hit⟩ := model _ (Finset.mem_image.mpr ⟨_,ht,rfl⟩)
      have inAux : l.1 ∈ aux := by
        by_contra off
        exact (Finset.mem_filter.mp picked.1).2 l hl off ((ext _ off).symm.trans hit)
      have sameTail : l ∈ tail aux r := picked.2 ▸ Finset.mem_filter.mpr ⟨hl,inAux⟩
      exact ⟨l,(Finset.mem_filter.mp sameTail).1,hit⟩
    · have existsHit : ∃ l : Literal Nat, ∃ _ : l ∈ r, ∃ _ : l.1 ∉ aux, a l.1 = l.2 := by
        simpa only [active,not_forall,not_imp,not_not] using used
      obtain ⟨l,hl,off,hit⟩ := existsHit
      exact ⟨l,hl,(ext _ off).trans hit⟩
  let small := reps.filter (fun r => (tail aux r).card ≤ 2)
  have covers : boundary ⊆ vars small := by
    intro v hv
    have off : v ∉ aux := fun h => Finset.disjoint_left.mp disjoint hv h
    obtain ⟨w,ext,model⟩ := neighbors v hv
    let back := LocalWitnessRepair.overwrite w v (a v)
    have backExt : ExtendsOff aux a back := by
      intro x hx
      by_cases same : x = v
      · subst x
        simp [back,LocalWitnessRepair.overwrite]
      · simpa [back,LocalWitnessRepair.overwrite,same] using ext x hx
    have missing : ¬ Holds back reps := fun yes => noRep ⟨back,backExt,yes⟩
    have rowMissing : ∃ r : Row, ∃ _ : r ∈ reps, ¬ ∃ l ∈ r, back l.1 = l.2 := by
      simpa only [Holds,not_forall,not_imp] using missing
    obtain ⟨r,hr,no⟩ := rowMissing
    obtain ⟨l,hl,hit⟩ := model r (source hr)
    have name : l.1 = v := by
      by_contra different
      exact no ⟨l,hl,by simpa [back,LocalWitnessRepair.overwrite,different] using hit⟩
    have few := tail_short (width r (source hr)) hl (name.symm ▸ off)
    exact mem_vars.mpr ⟨r,Finset.mem_filter.mpr ⟨hr,few⟩,l.2,by simpa only [← name] using hl⟩
  have uniq : Set.InjOn (tail aux) (↑small : Set Row) := by
    intro r hr q hq same
    obtain ⟨tr,htr,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
    obtain ⟨tq,htq,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
    rw [(rep_ok _ htr).2,(rep_ok _ htq).2] at same
    exact congrArg rep same
  have short : ∀ t ∈ small.image (tail aux), t.card ≤ 2 := by
    intro t h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hr).2
  have uses : ∀ t ∈ small.image (tail aux), ∀ l ∈ t, l.1 ∈ aux := by
    intro t h
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact fun _ hl => (Finset.mem_filter.mp hl).2
  have cap := short_tails_bound aux (small.image (tail aux)) short uses
  rw [Finset.card_image_of_injOn uniq] at cap
  have size : (vars small).card ≤ small.card*3 := by
    unfold vars
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun r hr =>
      Finset.card_image_le.trans (width r (source (Finset.mem_filter.mp hr).1)))
  exact (Finset.card_le_card covers).trans (size.trans (by omega))

def MixedOn (boundary : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ bit : Bool, ∃ v ∈ boundary, a v = bit

theorem mixed_aux_bound (f : Key) (aux boundary : Finset Nat)
    (separate : Disjoint boundary aux) (many : 1 < boundary.card) (width : ∀ r ∈ f, r.card ≤ 3)
    (exactProjection : ∀ a, Feasible aux f a ↔ MixedOn boundary a) :
    boundary.card ≤ 3 * (1 + 2*aux.card + (2*aux.card)^2) := by
  let zero : Nat → Bool := fun _ => false
  apply accepting_neighbors_aux_bound f aux boundary zero separate width
  · intro impossible
    obtain ⟨_,_,h⟩ := (exactProjection zero).mp impossible true
    contradiction
  · intro v used
    apply (exactProjection _).mpr
    obtain ⟨w,hw,away⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({v} : Finset Nat).card < boundary.card by simpa using many)
    have different : w ≠ v := by simpa using away
    intro bit
    cases bit
    · exact ⟨w,hw,by simp [zero,LocalWitnessRepair.overwrite,different]⟩
    · exact ⟨v,used,by simp [zero,LocalWitnessRepair.overwrite]⟩

theorem square_mixed_aux_bound (f : Key) (aux boundary : Finset Nat) {d : Nat}
    (size : boundary.card = d^2) (separate : Disjoint boundary aux) (many : 1 < boundary.card)
    (width : ∀ r ∈ f, r.card ≤ 3) (exactProjection : ∀ a, Feasible aux f a ↔ MixedOn boundary a) :
    d ≤ 4*(aux.card+1) := by
  have bound := mixed_aux_bound f aux boundary separate many width exactProjection
  rw [size] at bound
  have cap : 3*(1+2*aux.card+(2*aux.card)^2) ≤ (4*(aux.card+1))^2 := by
    nlinarith [Nat.zero_le aux.card]
  by_contra tooLarge
  have exceeds := Nat.pow_lt_pow_left (Nat.lt_of_not_ge tooLarge) (by decide : (2 : Nat) ≠ 0)
  exact (Nat.not_lt_of_ge (bound.trans cap)) exceeds

end CanonicalResidual.AuxiliaryProjection

#print axioms CanonicalResidual.AuxiliaryProjection.accepting_neighbors_aux_bound
#print axioms CanonicalResidual.AuxiliaryProjection.square_mixed_aux_bound
