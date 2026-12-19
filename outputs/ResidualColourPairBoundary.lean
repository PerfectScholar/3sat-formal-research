import ResidualColourTerminalPaddingEntry

/-! Exact universal neutrality for a list of two-name boundary supports. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBoundary

abbrev Hue := Fin 3

def seen (e : Edge) (v : Nat) : Bool := v == e.1 || v == e.2

theorem seen_exact {e : Edge} {v : Nat} : seen e v = true ↔ v = e.1 ∨ v = e.2 := by
  simp [seen,beq_iff_eq]

def allows (f : Nat → Hue) (e : Edge) (h : Hue) : Prop :=
  f e.1 = f e.2 ∨ h = f e.1 ∨ h = f e.2

def Universal (xs : List Edge) : Prop := ∀ f : Nat → Hue,∃ h,∀ e ∈ xs,allows f e h

def Common (xs : List Edge) : Prop := ∃ v,∀ e ∈ xs,seen e v = true

theorem common_universal {xs : List Edge} (common : Common xs) : Universal xs := by
  obtain ⟨v,all⟩ := common
  intro f
  refine ⟨f v,fun e used => ?_⟩
  rcases seen_exact.mp (all e used) with h | h
  · exact .inr (.inl (congrArg f h))
  · exact .inr (.inr (congrArg f h))

private theorem two_colour_choices (a b c d : Hue) :
    ∃ h : Hue,(a = b ∨ h = a ∨ h = b) ∧ (c = d ∨ h = c ∨ h = d) := by
  revert a b c d
  decide +kernel

theorem short_universal {xs : List Edge} (small : xs.length ≤ 2) : Universal xs := by
  intro f
  cases xs with
  | nil => exact ⟨0,by simp⟩
  | cons e tail =>
    cases tail with
    | nil => exact ⟨f e.1,by simp [allows]⟩
    | cons r rest =>
      have empty : rest = [] := by
        cases rest
        · rfl
        · simp at small
      subst rest
      obtain ⟨h,onE,onR⟩ := two_colour_choices (f e.1) (f e.2) (f r.1) (f r.2)
      refine ⟨h,fun x used => ?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact onE
      · exact onR

private theorem pair_from_two {e : Edge} {x y : Nat} (order : e.1 < e.2) (apart : x ≠ y)
    (first : seen e x = true) (last : seen e y = true) :
    e = (min x y,max x y) := by
  rcases seen_exact.mp first with hx | hx <;> rcases seen_exact.mp last with hy | hy
  · exact (apart (hx.trans hy.symm)).elim
  · rw [hx,hy,min_eq_left order.le,max_eq_right order.le]
  · rw [hx,hy,min_eq_right order.le,max_eq_left order.le]
  · exact (apart (hx.trans hy.symm)).elim

private theorem unique_overlap {e r : Edge} (ordE : e.1 < e.2) (ordR : r.1 < r.2) (apart : e ≠ r)
    {x y : Nat} (ex : seen e x = true) (ey : seen e y = true)
    (rx : seen r x = true) (ry : seen r y = true) : x = y := by
  by_contra different
  exact apart ((pair_from_two ordE different ex ey).trans (pair_from_two ordR different rx ry).symm)

abbrev Mask := Bool × Bool × Bool

def mask (es : Fin 3 → Edge) (v : Nat) : Mask := (seen (es 0) v,seen (es 1) v,seen (es 2) v)

def has (m : Mask) (i : Fin 3) : Bool := if i = 0 then m.1 else if i = 1 then m.2.1 else m.2.2

def full (m : Mask) : Bool := m.1 && m.2.1 && m.2.2

def forced (m : Mask) : Option Hue :=
  if m.1 && m.2.1 then some 2 else if m.1 && m.2.2 then some 1
  else if m.2.1 && m.2.2 then some 0 else none

def firstOf (m : Mask) : Fin 3 := if m.1 then 0 else if m.2.1 then 1 else 2

def spareColour (i c : Hue) : Hue := if i+1 = c then i+2 else i+1

def sideColour (i : Fin 3) (here there : Mask) (left : Bool) : Hue :=
  match forced here with
  | some c => c
  | none =>
    match forced there with
    | some c => spareColour i c
    | none => if left then i+1 else i+2

def witnessPaint (es : Fin 3 → Edge) (v : Nat) : Hue :=
  let here := mask es v
  match forced here with
  | some c => c
  | none =>
    let i := firstOf here
    if v = (es i).1 then sideColour i here (mask es (es i).2) true
    else sideColour i here (mask es (es i).1) false

theorem mask_at (es : Fin 3 → Edge) (v : Nat) (i : Fin 3) :
    has (mask es v) i = seen (es i) v := by
  fin_cases i <;> rfl

private theorem first_when_unforced (m : Mask) (i : Fin 3)
    (free : forced m = none) (live : has m i = true) : firstOf m = i := by
  have verified : ∀ (m : Mask) (i : Fin 3),forced m = none → has m i = true → firstOf m = i := by
    decide +kernel
  exact verified m i free live

private theorem paint_left (es : Fin 3 → Edge) (i : Fin 3) :
    witnessPaint es (es i).1 = sideColour i (mask es (es i).1) (mask es (es i).2) true := by
  have hit : has (mask es (es i).1) i = true := (mask_at es _ i).trans (seen_exact.mpr (.inl rfl))
  unfold witnessPaint
  dsimp only
  cases q : forced (mask es (es i).1) with
  | none =>
    rw [first_when_unforced _ _ q hit,ite_eq_left rfl]
  | some c => simp [sideColour,q]

private theorem paint_right (es : Fin 3 → Edge) (i : Fin 3) (apart : (es i).1 ≠ (es i).2) :
    witnessPaint es (es i).2 = sideColour i (mask es (es i).2) (mask es (es i).1) false := by
  have hit : has (mask es (es i).2) i = true := (mask_at es _ i).trans (seen_exact.mpr (.inr rfl))
  unfold witnessPaint
  dsimp only
  cases q : forced (mask es (es i).2) with
  | none =>
    rw [first_when_unforced _ _ q hit,ite_eq_right apart.symm]
  | some c => simp [sideColour,q]

private theorem masks_give_three_pairs (i : Fin 3) (a b : Mask)
    (liveA : has a i = true) (liveB : has b i = true) (limitedA : full a = false) (limitedB : full b = false)
    (common : ∀ j,has a j = true → has b j = true → j = i) :
    sideColour i a b true ≠ i ∧ sideColour i b a false ≠ i ∧
      sideColour i a b true ≠ sideColour i b a false := by
  let commonCheck (i : Fin 3) (a b : Mask) :=
    (List.finRange 3).all fun j => !(has a j && has b j) || j == i
  have ready : commonCheck i a b = true := by
    apply List.all_eq_true.mpr
    intro j _
    by_cases both : has a j = true ∧ has b j = true
    · simp [common j both.1 both.2]
    · have impossible : (has a j && has b j) = false :=
        Bool.eq_false_iff.mpr (fun h => both (Bool.and_eq_true_iff.mp h))
      simp [impossible]
  have table : ∀ (i : Fin 3) (a₀ a₁ a₂ b₀ b₁ b₂ : Bool),
      let a : Mask := (a₀,a₁,a₂)
      let b : Mask := (b₀,b₁,b₂)
      has a i = true → has b i = true → full a = false → full b = false →
      commonCheck i a b = true →
      sideColour i a b true ≠ i ∧ sideColour i b a false ≠ i ∧
        sideColour i a b true ≠ sideColour i b a false := by decide +kernel
  exact table i a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 liveA liveB limitedA limitedB ready


theorem triple_obstructs {xs : List Edge} (es : Fin 3 → Edge)
    (listed : ∀ i,es i ∈ xs) (ordered : ∀ i,(es i).1 < (es i).2)
    (distinct : Function.Injective es) (noTriple : ∀ v,full (mask es v) = false) : ¬ Universal xs := by
  intro tolerance
  obtain ⟨i,allowsAll⟩ := tolerance (witnessPaint es)
  let a := mask es (es i).1
  let b := mask es (es i).2
  have common (j : Fin 3) (left : has a j = true) (right : has b j = true) : j = i := by
    apply distinct
    exact (pair_from_two (ordered j) (ordered i).ne ((mask_at es _ j).symm.trans left)
      ((mask_at es _ j).symm.trans right)).trans (by rw [min_eq_left (ordered i).le,max_eq_right (ordered i).le])
  have ⟨notA,notB,unequal⟩ := masks_give_three_pairs i a b
    ((mask_at es _ i).trans (seen_exact.mpr (.inl rfl)))
    ((mask_at es _ i).trans (seen_exact.mpr (.inr rfl)))
    (noTriple _) (noTriple _) common
  have verdict := allowsAll (es i) (listed i)
  unfold allows at verdict
  rw [paint_left es i,paint_right es i (ordered i).ne] at verdict
  exact verdict.elim unequal (fun rest => rest.elim (fun h => notA h.symm) (fun h => notB h.symm))

private theorem pick_three {xs : List Edge} (distinct : xs.Nodup) (long : 2 < xs.length)
    (ordered : ∀ e ∈ xs,e.1 < e.2) (noCommon : ¬ Common xs) :
    ∃ a ∈ xs,∃ b ∈ xs,∃ c ∈ xs,a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ v,¬ (seen a v = true ∧ seen b v = true ∧ seen c v = true) := by
  classical
  cases xs with
  | nil => simp at long
  | cons a second =>
    cases second with
    | nil => simp at long
    | cons b rest =>
      obtain ⟨skipA,tail⟩ := List.nodup_cons.mp distinct
      obtain ⟨skipB,_⟩ := List.nodup_cons.mp tail
      have ab : a ≠ b := fun eq => skipA (List.mem_cons.mpr (.inl eq))
      have aLive : a ∈ a::b::rest := List.mem_cons_self
      have bLive : b ∈ a::b::rest := List.mem_cons_of_mem _ List.mem_cons_self
      by_cases share : ∃ v, seen a v = true ∧ seen b v = true
      · obtain ⟨x,ax,bx⟩ := share
        have escapes : ∃ c ∈ a::b::rest,seen c x ≠ true := by
          by_contra h
          push Not at h
          exact noCommon ⟨x,h⟩
        obtain ⟨c,used,no⟩ := escapes
        refine ⟨a,aLive,b,bLive,c,used,ab,fun h => no (h ▸ ax),fun h => no (h ▸ bx),?_⟩
        rintro v ⟨av,bv,cv⟩
        exact no ((unique_overlap (ordered a aLive) (ordered b bLive) ab av ax bv bx) ▸ cv)
      · have neRest : rest ≠ [] := by rintro rfl; simp at long
        obtain ⟨c,used⟩ := List.exists_mem_of_ne_nil _ neRest
        exact ⟨a,aLive,b,bLive,c,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ used),ab,
          fun h => skipA (List.mem_cons_of_mem _ (h ▸ used)),fun h => skipB (h ▸ used),
          fun v h => share ⟨v,h.1,h.2.1⟩⟩

theorem universal_iff {xs : List Edge} (distinct : xs.Nodup)
    (ordered : ∀ e ∈ xs,e.1 < e.2) : Universal xs ↔ xs.length ≤ 2 ∨ Common xs := by
  constructor
  · intro every
    classical
    by_cases small : xs.length ≤ 2
    · exact .inl small
    apply Or.inr
    by_contra no
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,noneTogether⟩ :=
      pick_three distinct (Nat.lt_of_not_ge small) ordered no
    let es (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
    have valid (i : Fin 3) : es i ∈ xs := by fin_cases i <;> simp [es,ha,hb,hc]
    have injective : Function.Injective es := by
      intro i j eq
      fin_cases i <;> fin_cases j <;>
        simp_all [es,Ne.symm ab,Ne.symm ac,Ne.symm bc]
    have blocked (v : Nat) : full (mask es v) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have ⟨⟨first,last⟩,third⟩ := (Bool.and_eq_true_iff.mp yes).imp Bool.and_eq_true_iff.mp id
      exact noneTogether v ⟨first,last,third⟩
    exact triple_obstructs es valid (fun i => ordered _ (valid i)) injective blocked every
  · rintro (short | common)
    · exact short_universal short
    · exact common_universal common

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBoundary
