import ResidualChoiceFrontierMajorityValueSplitTerminalCutBranch

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch

open Merge (Edges connected)
open SignedSharing (Form Triple Source)

theorem support_mono {f h : Form} (sub : f ⊆ h) : support f ⊆ support h := by
  intro e used
  obtain ⟨via,apart⟩ := List.mem_filter.mp (List.mem_dedup.mp used)
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp via
  exact List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,sub hr,he⟩,apart⟩)

theorem keep_mono {g h : Edges} (sub : g ⊆ h) {pins : Nat × Nat} {p x : Nat}
    (saved : keep g pins p x = true) : keep h pins p x = true := by
  obtain same | low | high := (keep_exact ..).mp saved
  · exact (keep_exact ..).mpr (.inl same)
  · exact (keep_exact ..).mpr (.inr (.inl (walk_mono (withoutVertex_mono sub p) low)))
  · exact (keep_exact ..).mpr (.inr (.inr (walk_mono (withoutVertex_mono sub p) high)))

theorem keepRow_mono {g h : Edges} (sub : g ⊆ h) {pins : Nat × Nat} {p : Nat} {r : Triple}
    (saved : keepRow g pins p r = true) : keepRow h pins p r = true := by
  obtain ⟨x,y,z⟩ := (keepRow_exact ..).mp saved
  exact (keepRow_exact ..).mpr ⟨keep_mono sub x,keep_mono sub y,keep_mono sub z⟩

def shrinks (f : Form) (g : Edges) (pins : Nat × Nat) (p : Nat) : Bool :=
  f.any fun r => !keepRow g pins p r

def pick (f : Form) (pins : Nat × Nat) (ps : List Nat) : Option Nat :=
  let g := support f
  ps.find? (shrinks f g pins)

def step (pins : Nat × Nat) (ps : List Nat) (f : Form) : Form :=
  (pick f pins ps).elim f (detachRows f pins)

def pivots (q : Query) : List Nat := q.2.1 :: q.2.2 :: Pivot.names q.1

def core (q : Query) : Query := ((step q.2 (pivots q))^[q.1.length] q.1,q.2)

def Stable (f : Form) (pins : Nat × Nat) (ps : List Nat) : Prop :=
  ∀ p ∈ ps,∀ r ∈ f,keepRow (support f) pins p r = true

theorem pick_none (f : Form) (pins : Nat × Nat) (ps : List Nat) :
    pick f pins ps = none ↔ Stable f pins ps := by
  simp only [pick,List.find?_eq_none,Stable,shrinks,List.any_eq_true,not_exists,not_and,
    Bool.not_eq_true',Bool.not_eq_false]

theorem step_sublist (pins : Nat × Nat) (ps : List Nat) (f : Form) : (step pins ps f).Sublist f := by
  cases h : pick f pins ps
  · simp [step,h]
  · simpa only [step,h,Option.elim_some,detachRows] using (List.filter_sublist (l := f))

theorem step_decreases {f : Form} {pins : Nat × Nat} {ps : List Nat} {p : Nat}
    (chosen : pick f pins ps = some p) : (step pins ps f).length < f.length := by
  have test := List.find?_some (p := shrinks f (support f) pins) chosen
  obtain ⟨r,used,rejected⟩ := List.any_eq_true.mp test
  rw [step,chosen,Option.elim_some,detachRows]
  have off : keepRow (support f) pins p r = false := by simpa only [Bool.not_eq_true'] using rejected
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,used,Bool.eq_false_iff.mp off⟩

theorem iterate_sublist (n : Nat) (pins : Nat × Nat) (ps : List Nat) (f : Form) :
    ((step pins ps)^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist ..).trans ih

theorem core_sublist (q : Query) : (core q).1.Sublist q.1 := iterate_sublist ..

theorem iterate_stable (n : Nat) {f : Form} (pins : Nat × Nat) (ps : List Nat) (fuel : f.length ≤ n) :
    Stable ((step pins ps)^[n] f) pins ps := by
  induction n generalizing f with
  | zero =>
    obtain rfl : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Stable]
  | succ n ih =>
    cases h : pick f pins ps with
    | none =>
      have fixed : step pins ps f = f := by simp [step,h]
      rw [Function.iterate_fixed fixed]
      exact (pick_none ..).mp h
    | some p =>
      rw [Function.iterate_succ_apply]
      exact ih (by have lt := step_decreases h; omega)

theorem core_stable (q : Query) : Stable (core q).1 q.2 (pivots q) := iterate_stable _ _ _ le_rfl

theorem step_keeps_stable {h f : Form} {pins : Nat × Nat} {ps : List Nat}
    (stable : Stable h pins ps) (sub : h ⊆ f) : h ⊆ step pins ps f := by
  intro r used
  cases hPick : pick f pins ps with
  | none => simpa only [step,hPick,Option.elim_none] using sub used
  | some p =>
    have among : p ∈ ps := List.mem_of_find?_eq_some hPick
    rw [step,hPick,Option.elim_some,detachRows]
    exact List.mem_filter.mpr ⟨sub used,keepRow_mono (support_mono sub) (stable p among r used)⟩

theorem core_greatest (q : Query) {h : Form} (stable : Stable h q.2 (pivots q)) (sub : h ⊆ q.1) :
    h ⊆ (core q).1 := by
  have after (n : Nat) : h ⊆ ((step q.2 (pivots q))^[n] q.1) := by
    induction n with
    | zero => exact sub
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_keeps_stable stable ih
  exact after _

theorem step_pinned (pins : Nat × Nat) (ps : List Nat) (f : Form) :
    Pinned (step pins ps f,pins) ↔ Pinned (f,pins) := by
  cases h : pick f pins ps with
  | none => simp [step,h]
  | some p => simpa only [step,h,Option.elim_some,detach] using (detach_pinned (f,pins) p)

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q := by
  have preserve (n : Nat) : Pinned (((step q.2 (pivots q))^[n] q.1),q.2) ↔ Pinned q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_pinned,ih]
  exact preserve _

def solve (q : Query) : Option Bool := (Pivot.solve (core q)).or (Pivot.solve q)

theorem solve_sound {q : Query} {b : Bool} (answer : solve q = some b) :
    b = true ↔ Pinned q := by
  cases h : Pivot.solve (core q) with
  | none => exact Pivot.solve_sound (by simpa [solve,h] using answer)
  | some c =>
    have checked : Pivot.solve (core q) = some b := by simpa [solve,h] using answer
    exact (Pivot.solve_sound checked).trans (core_pinned q)

theorem solve_retains {q : Query} {b : Bool} (answer : Pivot.solve q = some b) : solve q = some b := by
  cases h : Pivot.solve (core q) with
  | none => simpa [solve,h] using answer
  | some c =>
    have equal : c = b := Bool.eq_iff_iff.mpr
      ((Pivot.solve_sound h).trans ((core_pinned q).trans (Pivot.solve_sound answer).symm))
    simp [solve,h,equal]

theorem solve_after_core {q : Query} {b : Bool} (answer : Pivot.solve (core q) = some b) : solve q = some b :=
  by simp [solve,answer]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch
