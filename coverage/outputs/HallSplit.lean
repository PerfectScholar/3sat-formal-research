
import ResidualChoiceHallCore

/-! Equal Hall deficit under splitting one color into two and adding one two-option
bridge row. The least maximum-deficit set transports exactly, including the bridge. -/
namespace CanonicalResidual.Coverage.HallSplit

open Finset ChoiceCapacity.HallCore

variable {I C : Type} [DecidableEq I] [DecidableEq C]

def someEmb (X : Type) : X ↪ Option X := ⟨some, fun _ _ h => Option.some.inj h⟩

omit [DecidableEq I] in
@[simp] theorem someEmb_apply (a : I) : someEmb I a = some a := rfl

def collapse (c : C) : Option C → C
  | none => c
  | some a => a

def bridge (c : C) : Finset (Option C) := {none, some c}

def expanded (c : C) (u : I → Finset (Option C)) : Option I → Finset (Option C)
  | none => bridge c
  | some i => u i

def liftRows (rows : Finset I) (takeBridge : Bool) : Finset (Option I) :=
  if takeBridge then insert none (rows.map (someEmb I)) else rows.map (someEmb I)

def Touch (c : C) (s : Finset (Option C)) : Prop := none ∈ s ∨ some c ∈ s

def Both (c : C) (s : Finset (Option C)) : Prop := none ∈ s ∧ some c ∈ s

instance (c : C) (s : Finset (Option C)) : Decidable (Touch c s) := by unfold Touch; infer_instance
instance (c : C) (s : Finset (Option C)) : Decidable (Both c s) := by unfold Both; infer_instance

private theorem card_without (c : C) (s : Finset (Option C)) :
    ((s.image (collapse c)).card : Int) = s.card - (if Both c s then 1 else 0) := by
  have inj {x : Finset (Option C)} (no : ¬ Both c x) : Set.InjOn (collapse c) x := by
    intro a ha b hb same
    cases a <;> cases b <;> simp only [collapse] at same
    · rfl
    · subst_vars
      exact (no ⟨ha,hb⟩).elim
    · subst_vars
      exact (no ⟨hb,ha⟩).elim
    · exact congrArg some same
  by_cases h : Both c s
  · have same : (s.erase none).image (collapse c) = s.image (collapse c) := by
      ext a
      simp only [mem_image,mem_erase]
      constructor
      · rintro ⟨x,⟨_,hx⟩,rfl⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        cases x with
        | none => exact ⟨some c,⟨by simp,h.2⟩,rfl⟩
        | some b => exact ⟨some b,⟨by simp,hx⟩,rfl⟩
    have no : ¬ Both c (s.erase none) := fun h => (mem_erase.mp h.1).1 rfl
    rw [← same,card_image_of_injOn (inj no),card_erase_of_mem h.1,ite_eq_left h]
    have pos := card_pos.mpr ⟨none,h.1⟩
    omega
  · simp [card_image_of_injOn (inj h),h]

private theorem touch_image (c : C) (s : Finset (Option C)) :
    c ∈ s.image (collapse c) ↔ Touch c s := by
  constructor
  · rintro h
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    cases a with
    | none => exact Or.inl ha
    | some b => exact Or.inr (congrArg some eq ▸ ha)
  · rintro (h | h)
    · exact mem_image.mpr ⟨none,h,rfl⟩
    · exact mem_image.mpr ⟨some c,h,rfl⟩

private theorem card_with (c : C) (s : Finset (Option C)) :
    (((s ∪ bridge c).card : Nat) : Int) =
      (s.image (collapse c)).card + 1 + (if Touch c s then 0 else 1) := by
  have h : Both c (s ∪ bridge c) := by simp [Both,bridge]
  have merge : (s ∪ bridge c).image (collapse c) = insert c (s.image (collapse c)) := by
    rw [image_union]
    simp [bridge,collapse,union_singleton]
  have eq := card_without c (s ∪ bridge c)
  rw [merge,ite_eq_left h] at eq
  by_cases hot : Touch c s
  · rw [ite_eq_left hot,insert_eq_of_mem ((touch_image c s).mpr hot)] at *
    omega
  · have fresh : c ∉ s.image (collapse c) := mt (touch_image c s).mp hot
    rw [card_insert_of_notMem fresh] at eq
    simp only [ite_eq_right hot]
    omega

private theorem lift_false_neighbors (c : C) (u : I → Finset (Option C)) (s : Finset I) :
    neighbors (expanded c u) (liftRows s false) = neighbors u s := by
  ext a
  simp [neighbors,liftRows,expanded,mem_biUnion]

private theorem lift_true_neighbors (c : C) (u : I → Finset (Option C)) (s : Finset I) :
    neighbors (expanded c u) (liftRows s true) = neighbors u s ∪ bridge c := by
  ext a
  simp [neighbors,liftRows,expanded, mem_biUnion, or_comm]

omit [DecidableEq I] in
private theorem projected_neighbors (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) (s : Finset I) :
    (neighbors u s).image (collapse c) = neighbors t s := by
  ext a
  simp only [neighbors,mem_image,mem_biUnion]
  constructor
  · rintro ⟨b,⟨i,hi,hb⟩,rfl⟩
    exact ⟨i,hi,projects i ▸ mem_image.mpr ⟨b,hb,rfl⟩⟩
  · rintro ⟨i,hi,ha⟩
    rw [← projects i] at ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact ⟨b,⟨i,hi,hb⟩,rfl⟩

private theorem lifted_card (s : Finset I) (b : Bool) :
    (liftRows s b).card = s.card + (if b then 1 else 0) := by
  cases b
  · simp [liftRows]
  · have fresh : none ∉ s.map (someEmb I) := by simp []
    simp [liftRows,card_insert_of_notMem fresh]

theorem gap_without (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) (s : Finset I) :
    gap (expanded c u) (liftRows s false) =
      gap t s - (if Both c (neighbors u s) then 1 else 0) := by
  have eq := card_without c (neighbors u s)
  rw [projected_neighbors t u c projects] at eq
  simp only [gap,lift_false_neighbors,lifted_card,Bool.false_eq_true,ite_false,Nat.add_zero]
  omega

theorem gap_with (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) (s : Finset I) :
    gap (expanded c u) (liftRows s true) =
      gap t s - (if Touch c (neighbors u s) then 0 else 1) := by
  have eq := card_with c (neighbors u s)
  rw [projected_neighbors t u c projects] at eq
  simp only [gap,lift_true_neighbors,lifted_card,ite_true,Nat.cast_add,Nat.cast_one]
  omega

variable [Fintype I]

def projectRows (s : Finset (Option I)) : Finset I := univ.filter (fun i => some i ∈ s)

@[simp] theorem mem_projectRows {s : Finset (Option I)} {i : I} :
    i ∈ projectRows s ↔ some i ∈ s := by simp [projectRows]

theorem reconstruct (s : Finset (Option I)) :
    liftRows (projectRows s) (decide (none ∈ s)) = s := by
  ext a
  cases a <;> by_cases h : (none : Option I) ∈ s <;> simp [liftRows,h]

omit [Fintype I] in
theorem max_iff (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) (d : Int)
    (old : Maximum t d) (s : Finset I) (b : Bool) :
    gap (expanded c u) (liftRows s b) = d ↔
      gap t s = d ∧ (if b then Touch c (neighbors u s) else ¬ Both c (neighbors u s)) := by
  have bound := old.1 s
  cases b
  · rw [gap_without t u c projects]
    by_cases h : Both c (neighbors u s)
    · simp [h]; omega
    · simp [h]
  · rw [gap_with t u c projects]
    by_cases h : Touch c (neighbors u s)
    · simp [h]
    · simp [h]; omega

def leastLift (c : C) (u : I → Finset (Option C)) (s : Finset I) : Finset (Option I) :=
  liftRows s (decide (Both c (neighbors u s)))

omit [Fintype I] in
theorem lift_attains (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) (s : Finset I) :
    gap (expanded c u) (leastLift c u s) = gap t s := by
  by_cases hit : Both c (neighbors u s)
  · have touch : Touch c (neighbors u s) := Or.inl hit.1
    simp [leastLift,hit,gap_with t u c projects,touch]
  · simp [leastLift,hit,gap_without t u c projects]

/-- No increase even for a row set using only part of the expanded component. -/
theorem gap_upper_project (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) (S : Finset (Option I)) :
    gap (expanded c u) S ≤ gap t (projectRows S) := by
  conv_lhs => rw [← reconstruct S]
  by_cases h : (none : Option I) ∈ S
  · rw [decide_eq_true h,gap_with t u c projects]
    split <;> omega
  · rw [decide_eq_false h,gap_without t u c projects]
    split <;> omega

theorem maximum_transport (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) (d : Int) :
    Maximum (expanded c u) d ↔ Maximum t d := by
  constructor
  · rintro ⟨bound,S,hs⟩
    have oldBound (s : Finset I) : gap t s ≤ d := by
      rw [← lift_attains t u c projects s]
      exact bound _
    refine ⟨oldBound,projectRows S,?_⟩
    have h := gap_upper_project t u c projects S
    rw [hs] at h
    exact le_antisymm (oldBound _) h
  · rintro ⟨bound,s,hs⟩
    exact ⟨fun S => (gap_upper_project t u c projects S).trans (bound _),
      leastLift c u s,(lift_attains t u c projects s).trans hs⟩

theorem lift_below_exact (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) {s : Finset I} {S : Finset (Option I)}
    (inside : s ⊆ projectRows S)
    (eqGap : gap (expanded c u) S = gap t (projectRows S)) :
    leastLift c u s ⊆ S := by
  intro i hi
  cases i with
  | some i =>
    apply mem_projectRows.mp
    apply inside
    by_cases b : Both c (neighbors u s) <;>
      simpa [leastLift,liftRows,b] using hi
  | none =>
    have both : Both c (neighbors u s) := by
      by_contra nb
      simp [leastLift,liftRows,nb] at hi
    by_contra no
    have nest : neighbors u s ⊆ neighbors u (projectRows S) := by
      intro a ha
      obtain ⟨j,hj,hcolor⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨j,inside hj,hcolor⟩
    have both' : Both c (neighbors u (projectRows S)) := ⟨nest both.1,nest both.2⟩
    have eq : liftRows (projectRows S) false = S := by simpa [no] using reconstruct S
    have loss := gap_without t u c projects (projectRows S)
    rw [eq,ite_eq_left both'] at loss
    omega


structure Extension {J D : Type} [DecidableEq J] [DecidableEq D]
    (t : I → Finset C) (u : J → Finset D) where
  project : Finset J → Finset I
  lift : Finset I → Finset J
  inverse : ∀ s, project (lift s) = s
  gap_lift : ∀ s, gap u (lift s) = gap t s
  upper : ∀ S, gap u S ≤ gap t (project S)
  below : ∀ {s S}, s ⊆ project S → gap u S = gap t (project S) → lift s ⊆ S

namespace Extension

variable {J D K E : Type} [DecidableEq J] [DecidableEq D] [DecidableEq K] [DecidableEq E]
variable {t : I → Finset C} {u : J → Finset D} {v : K → Finset E}

def trans (first : Extension t u) (second : Extension u v) : Extension t v where
  project := first.project ∘ second.project
  lift := second.lift ∘ first.lift
  inverse s := by simp [first.inverse,second.inverse]
  gap_lift s := by simp [first.gap_lift,second.gap_lift]
  upper S := (second.upper S).trans (first.upper _)
  below := by
    intro s S h equal
    have low := second.upper S
    have high := first.upper (second.project S)
    change gap v S = gap t (first.project (second.project S)) at equal
    have middle : gap u (second.project S) = gap t (first.project (second.project S)) := by omega
    exact second.below (first.below h middle) (equal.trans middle.symm)

omit [DecidableEq I] [Fintype I] in
theorem within_iff (e : Extension t u) (d : Int) :
    (∀ S, gap u S ≤ d) ↔ ∀ s, gap t s ≤ d := by
  exact ⟨fun h s => (e.gap_lift s) ▸ h (e.lift s),
    fun h S => (e.upper S).trans (h _)⟩

omit [DecidableEq I] [Fintype I] in
theorem least_core (e : Extension t u) {d : Int} (old : Maximum t d)
    {s : Finset I} (hit : gap t s = d) (least : ∀ r, gap t r = d → s ⊆ r) :
    gap u (e.lift s) = d ∧ ∀ S, gap u S = d → e.lift s ⊆ S := by
  refine ⟨(e.gap_lift s).trans hit,fun S hs => ?_⟩
  have upper := e.upper S
  have eq : gap t (e.project S) = d := le_antisymm (old.1 _) (hs ▸ upper)
  exact e.below (least _ eq) (hs.trans eq.symm)

end Extension

def splitExtension (t : I → Finset C) (u : I → Finset (Option C)) (c : C)
    (projects : ∀ i, (u i).image (collapse c) = t i) : Extension t (expanded c u) where
  project := projectRows
  lift := leastLift c u
  inverse s := by
    ext i
    by_cases h : Both c (neighbors u s) <;> simp [leastLift,liftRows,h]
  gap_lift := lift_attains t u c projects
  upper := gap_upper_project t u c projects
  below := lift_below_exact t u c projects

end CanonicalResidual.Coverage.HallSplit

#print axioms CanonicalResidual.Coverage.HallSplit.maximum_transport
#print axioms CanonicalResidual.Coverage.HallSplit.Extension.least_core
#print axioms CanonicalResidual.Coverage.HallSplit.splitExtension


