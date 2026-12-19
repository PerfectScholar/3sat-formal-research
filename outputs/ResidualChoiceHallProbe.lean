import ResidualChoiceHallCore
import ResidualChoiceDeficitReserve

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe

open ConflictTransversal ConflictTransversal.ClassRelaxation
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)
open HallCore Finset

def colors (q : Input) (i : At q) : Finset Color := ((menu q q.1.1[i.val]).map Prod.snd).toFinset

theorem offered_color {q : Input} (shape : Shape q) (i : At q) {x : OptionLabel}
    (available : (system q shape).offers i x) : x.2 ∈ colors q i :=
  List.mem_toFinset.mpr (List.mem_map_of_mem ((menu_exact shape i x).mpr available))

private def paddedColors (k : Nat) (cs : Finset Color) : Finset Choice := (credits k).toFinset ∪ cs.image code

private theorem credits_card (k : Nat) : (credits k).toFinset.card = k := by
  unfold credits
  rw [List.toFinset_card_of_nodup (List.nodup_range.map ticket_injective)]
  simp

private theorem ticket_outside (k : Nat) (cs : Finset Color) : ticket k ∉ paddedColors k cs := by
  intro h
  rcases mem_union.mp h with old | real
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp old)
    exact (Nat.ne_of_lt (List.mem_range.mp hi)) (ticket_injective eq)
  · obtain ⟨c,_,eq⟩ := mem_image.mp real
    exact code_ne_ticket c k eq

private theorem padded_union {I : Type} [DecidableEq I] (k : Nat) (t : I → Finset Color)
    (s : Finset I) (nonempty : s.Nonempty) :
    (s.biUnion (fun i => paddedColors k (t i))).card = k + (neighbors t s).card := by
  have setEq : s.biUnion (fun i => paddedColors k (t i)) =
      (credits k).toFinset ∪ (neighbors t s).image code := by
    ext c
    simp only [paddedColors,neighbors,mem_biUnion,mem_union,mem_image]
    constructor
    · rintro ⟨i,hi,h | ⟨a,fit,eq⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,⟨i,hi,fit⟩,eq⟩
    · rintro (ticket | ⟨a,⟨i,hi,fit⟩,eq⟩)
      · obtain ⟨i,hi⟩ := nonempty
        exact ⟨i,hi,Or.inl ticket⟩
      · exact ⟨i,hi,Or.inr ⟨a,fit,eq⟩⟩
  have noOverlap : Disjoint (credits k).toFinset ((neighbors t s).image code) := disjoint_left.mpr (by
    intro c ct cr
    obtain ⟨a,_,rfl⟩ := mem_image.mp cr
    obtain ⟨i,_,hit⟩ := List.mem_map.mp (List.mem_toFinset.mp ct)
    exact ticket_ne_code i a hit)
  rw [setEq,card_union_of_disjoint noOverlap,credits_card,card_image_of_injective _ code_injective]

private theorem padded_hall {I : Type} [DecidableEq I] [Finite I] (k : Nat) (t : I → Finset Color) :
    (∃ f : I → Choice, Function.Injective f ∧ ∀ i, f i ∈ paddedColors k (t i)) ↔
      ∀ s, gap t s ≤ (k : Int) := by
  rw [← all_card_le_biUnion_card_iff_existsInjective' (fun i => paddedColors k (t i))]
  constructor
  · intro hall s
    by_cases hs : s.Nonempty
    · have h := hall s
      rw [padded_union k t s hs] at h
      unfold gap
      omega
    · have eq : s = ∅ := not_nonempty_iff_eq_empty.mp hs
      simp [eq,gap,neighbors]
  · intro hall s
    by_cases hs : s.Nonempty
    · rw [padded_union k t s hs]
      have h := hall s
      unfold gap at h
      omega
    · have eq : s = ∅ := not_nonempty_iff_eq_empty.mp hs
      simp [eq]

private theorem matchable_at (r : Lists) (n : Nat) (eq : r.length = n) :
    Matchable r ↔ ∃ f : Fin n → Choice, Function.Injective f ∧
      ∀ i, f i ∈ r[i.val]'(eq.symm ▸ i.isLt) := by
  subst n
  rfl

private theorem padded_length (q : Input) (k : Nat) : (padded q k).length = q.1.1.length := by simp [padded]

private theorem padded_at (q : Input) (k : Nat) (i : At q) (c : Choice) :
    c ∈ (padded q k)[i.val]'((padded_length q k).symm ▸ i.isLt) ↔ c ∈ paddedColors k (colors q i) := by
  simp only [padded,List.getElem_map,List.mem_append,paddedColors,mem_union,List.mem_toFinset,colors,
    mem_image,List.mem_map,Function.comp_apply]
  constructor
  · rintro (credit | ⟨x,used,rfl⟩)
    · exact Or.inl credit
    · exact Or.inr ⟨x.2,⟨x,used,rfl⟩,rfl⟩
  · rintro (credit | ⟨_,⟨x,used,rfl⟩,rfl⟩)
    · exact Or.inl credit
    · exact Or.inr ⟨x,used,rfl⟩

theorem within_hall (q : Input) (k : Nat) : within q k = true ↔ ∀ s, gap (colors q) s ≤ (k : Int) := by
  rw [within,decideMatch_exact,matchable_at _ _ (padded_length q k)]
  simp only [padded_at,padded_hall]

private theorem gap_image {I : Type} [DecidableEq I] {p : I → Prop} (t : I → Finset Color)
    (s : Finset {x // p x}) : gap (fun i => t i.val) s = gap t (s.image Subtype.val) := by
  have near : neighbors (fun i : {x // p x} => t i.val) s = neighbors t (s.image Subtype.val) := by
    ext c
    simp only [neighbors,mem_biUnion,mem_image]
    constructor
    · rintro ⟨i,hi,hc⟩
      exact ⟨i.val,⟨i,hi,rfl⟩,hc⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,hc⟩
      exact ⟨i,hi,hc⟩
  rw [gap,gap,near,card_image_of_injective _ Subtype.val_injective]

private theorem missing_hall (q : Input) (i : At q) (k : Nat) :
    (∀ s : Finset {j : At q // j ≠ i}, gap (fun j => colors q j.val) s ≤ (k : Int)) ↔
      ∀ s : Finset (At q), i ∉ s → gap (colors q) s ≤ (k : Int) := by
  constructor
  · intro h s off
    have bound := h (s.subtype (· ≠ i))
    have eq : (s.subtype (· ≠ i)).image Subtype.val = s := by
      ext j
      simp only [mem_image,mem_subtype]
      constructor
      · rintro ⟨j,h,rfl⟩; exact h
      · intro hj
        exact ⟨⟨j,fun eq => off (eq ▸ hj)⟩,hj,rfl⟩
    rwa [gap_image,eq] at bound
  · intro h s
    rw [gap_image]
    apply h
    intro hit
    obtain ⟨j,_,eq⟩ := mem_image.mp hit
    exact j.property eq

/-- A private ticket keeps row indices fixed while taking one row out of the Hall test. -/
def replaced (q : Input) (k i : Nat) : Lists := (padded q k).set i [ticket k]

def deletionTest (q : Input) (k i : Nat) : Bool := decideMatch (replaced q k i)

private theorem replacement_length (q : Input) (k i : Nat) :
    (replaced q k i).length = q.1.1.length := by simp [replaced,padded]

private theorem replacement_outside (q : Input) (k : Nat) (i j : At q) (off : j ≠ i) (a : Choice) :
    a ∈ (replaced q k i.val)[j.val]'((replacement_length q k i.val).symm ▸ j.isLt) ↔
      a ∈ paddedColors k (colors q j) := by
  have ne : i.val ≠ j.val := fun eq => off (Fin.ext eq.symm)
  simp only [replaced,List.getElem_set_ne ne]
  exact padded_at q k j a

theorem deletion_exact (q : Input) (k : Nat) (i : At q) :
    deletionTest q k i.val = true ↔ ∀ s : Finset (At q), i ∉ s → gap (colors q) s ≤ (k : Int) := by
  rw [deletionTest,decideMatch_exact,matchable_at _ _ (replacement_length q k i.val),← missing_hall,← padded_hall]
  constructor
  · rintro ⟨f,inj,each⟩
    exact ⟨fun j => f j.val,fun _ _ eq => Subtype.ext (inj eq),fun j =>
      (replacement_outside q k i j.val j.property _).mp (each j.val)⟩
  · rintro ⟨f,inj,each⟩
    let pick (j : At q) := if h : j ≠ i then f ⟨j,h⟩ else ticket k
    have off (j : {j : At q // j ≠ i}) : f j ≠ ticket k := fun eq => ticket_outside k (colors q j.val) (eq ▸ each j)
    refine ⟨pick,fun a b eq => ?_,fun j => ?_⟩
    · by_cases ha : a ≠ i <;> by_cases hb : b ≠ i
      · have same : f ⟨a,ha⟩ = f ⟨b,hb⟩ := by simpa [pick,ha,hb] using eq
        exact congrArg Subtype.val (inj same)
      · obtain rfl := not_not.mp hb
        exact (off ⟨a,ha⟩ (by simpa [pick,ha] using eq)).elim
      · obtain rfl := not_not.mp ha
        exact (off ⟨b,hb⟩ (by simpa [pick,hb] using eq.symm)).elim
      · exact (not_not.mp ha).trans (not_not.mp hb).symm
    · by_cases h : j ≠ i
      · exact (replacement_outside q k i j h _).mpr (by simpa [pick,h] using each ⟨j,h⟩)
      · obtain rfl := not_not.mp h
        simp [pick,replaced]

theorem ordinary_gap {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card) :
    Maximum (colors q) (q.1.1.length - m.colors.card : Nat) := by
  let d := q.1.1.length - m.colors.card
  have upper := (within_hall q d).mp ((within_exact shape m largest d).mpr le_rfl)
  refine ⟨upper,?_⟩
  by_cases zero : d = 0
  · refine ⟨∅,?_⟩
    change gap (colors q) ∅ = (d : Int)
    simp [zero,gap,neighbors]
  · have impossible : within q (d-1) ≠ true := fun hit => by
      have fits := (within_exact shape m largest _).mp hit
      change d ≤ d - 1 at fits
      omega
    have tooSmall := mt (within_hall q (d-1)).mpr impossible
    push Not at tooSmall
    obtain ⟨s,hs⟩ := tooSmall
    have top := upper s
    refine ⟨s,?_⟩
    change gap (colors q) s = (d : Int)
    omega

def core (q : Input) (d : Nat) : List Nat :=
  if d = 0 then [] else (List.range q.1.1.length).filter (deletionTest q (d-1))

theorem core_exact {q : Input} {d : Nat} {s : Finset (At q)} (upper : ∀ u, gap (colors q) u ≤ (d : Int))
    (hits : gap (colors q) s = (d : Int)) (least : ∀ u, gap (colors q) u = (d : Int) → s ⊆ u)
    (i : At q) : i.val ∈ core q d ↔ i ∈ s := by
  by_cases zero : d = 0
  · have eq : s ⊆ ∅ := least ∅ (by simp [zero,gap,neighbors])
    exact ⟨by simp [core,zero],fun hi => (notMem_empty _ (eq hi)).elim⟩
  · simp only [core,zero,ite_false,List.mem_filter,List.mem_range,i.isLt,true_and,deletion_exact]
    constructor
    · intro probe
      by_contra away
      have small := probe s away
      omega
    · intro member u away
      have max := upper u
      have neq : gap (colors q) u ≠ (d : Int) := fun hit => away (least u hit member)
      omega

def fullCore (q : Input) : List Nat := ((measure q q.1.1.length).map (core q)).getD []

theorem fullCore_eq {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card) :
    fullCore q = core q (q.1.1.length - m.colors.card) := by
  have bound := Nat.sub_le q.1.1.length m.colors.card
  rw [fullCore,measure_exact shape m largest,ite_eq_left bound]
  rfl

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe
