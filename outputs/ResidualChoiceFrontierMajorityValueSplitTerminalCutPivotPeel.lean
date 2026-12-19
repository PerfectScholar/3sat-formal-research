import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivot

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot

open SignedSharing (Form Triple Source rowHolds)

def rowNames (r : Triple) : List Nat := [r.1,r.2.1,r.2.2]

def names (f : Form) : List Nat := f.flatMap rowNames

theorem mem_names {f : Form} {p : Nat} : p ∈ names f ↔ ∃ r ∈ f, mentions r p = true := by
  simp only [names,rowNames,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,mentions_exact]
  constructor <;> rintro ⟨r,hr,h⟩ <;> exact ⟨r,hr,h.imp Eq.symm (fun w => w.imp Eq.symm Eq.symm)⟩

def eligible (f : Form) (pins : Nat × Nat) (p : Nat) : Bool :=
  p != pins.1 && p != pins.2 && accepts (incident f p) p

def pick (f : Form) (pins : Nat × Nat) : Option Nat := (names f).find? (eligible f pins)

def step (pins : Nat × Nat) (f : Form) : Form :=
  (pick f pins).elim f (erase f)

def core (q : Query) : Query := ((step q.2)^[q.1.length] q.1,q.2)

theorem eligible_exact (f : Form) (pins : Nat × Nat) (p : Nat) :
    eligible f pins p = true ↔ p ≠ pins.1 ∧ p ≠ pins.2 ∧ Universal (incident f p) p := by
  simp only [eligible,Bool.and_eq_true,bne_iff_ne,accepts_exact,and_assoc]

theorem pick_none (f : Form) (pins : Nat × Nat) :
    pick f pins = none ↔ ∀ p ∈ names f,eligible f pins p = false := by
  simp only [pick,List.find?_eq_none,Bool.eq_false_iff]

theorem step_sublist (pins : Nat × Nat) (f : Form) : (step pins f).Sublist f := by
  cases h : pick f pins
  · simp [step,h]
  · simpa only [step,h,Option.elim_some,erase] using (List.filter_sublist (l := f))

theorem step_decreases {f : Form} {pins : Nat × Nat} {p : Nat} (chosen : pick f pins = some p) :
    (step pins f).length < f.length := by
  obtain ⟨r,hr,touched⟩ := mem_names.mp (List.mem_of_find?_eq_some chosen)
  rw [step,chosen,Option.elim_some,erase]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by simp [touched]⟩

theorem iterate_sublist (n : Nat) (pins : Nat × Nat) (f : Form) :
    ((step pins)^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist ..).trans ih

theorem core_sublist (q : Query) : (core q).1.Sublist q.1 := iterate_sublist ..

theorem iterate_closed (n : Nat) {f : Form} (pins : Nat × Nat) (fuel : f.length ≤ n) :
    pick ((step pins)^[n] f) pins = none := by
  induction n generalizing f with
  | zero =>
    obtain rfl : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    rfl
  | succ n ih =>
    cases h : pick f pins with
    | none =>
      have fixed : step pins f = f := by simp [step,h]
      simpa only [Function.iterate_fixed fixed] using h
    | some p =>
      rw [Function.iterate_succ_apply]
      exact ih (by have lt := step_decreases h; omega)

theorem core_closed (q : Query) : pick (core q).1 q.2 = none := iterate_closed _ _ le_rfl

theorem step_pinned (pins : Nat × Nat) (f : Form) : Pinned (step pins f,pins) ↔ Pinned (f,pins) := by
  cases h : pick f pins with
  | none => simp [step,h]
  | some p =>
    have eligibleNow := List.find?_some (p := eligible f pins) h
    obtain ⟨notFirst,notSecond,_⟩ := (eligible_exact f pins p).mp eligibleNow
    have safe : accepts (incident f p) p = true := (accepts_exact ..).mpr
      ((eligible_exact ..).mp eligibleNow).2.2
    rw [step,h,Option.elim_some]
    constructor
    · rintro ⟨b,base,lo,hi⟩
      obtain ⟨v,model⟩ := (erase_projects safe b).mp base
      exact ⟨setBit b p v,model,by simpa [setBit,Ne.symm notFirst] using lo,
        by simpa [setBit,Ne.symm notSecond] using hi⟩
    · rintro ⟨b,model,lo,hi⟩
      have update : setBit b p (b p) = b := by
        funext x
        by_cases same : x = p <;> simp [setBit,same]
      exact ⟨b,(erase_projects safe b).mpr ⟨b p,by rwa [update]⟩,lo,hi⟩

theorem iterate_pinned (n : Nat) (pins : Nat × Nat) (f : Form) :
    Pinned ((step pins)^[n] f,pins) ↔ Pinned (f,pins) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_pinned,ih]

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q := iterate_pinned ..

def solve (q : Query) : Option Bool := (decide (core q)).or (decide q)

theorem solve_sound {q : Query} {b : Bool} (answer : solve q = some b) :
    b = true ↔ Pinned q := by
  cases h : decide (core q) with
  | none => exact decide_sound (by simpa [solve,h] using answer)
  | some c => exact (decide_sound (q := core q) (b := b) (by simpa [solve,h] using answer)).trans (core_pinned q)

theorem solve_total {q : Query}
    (coverage : oneException (component (support (core q).1) (core q).2.1) = true) :
    ∃ b,solve q = some b := by
  obtain ⟨b,h⟩ := decide_total coverage
  exact ⟨b,by simp [solve,h]⟩

theorem solve_retains {q : Query} {b : Bool} (answer : decide q = some b) : solve q = some b := by
  cases h : decide (core q) with
  | none => simpa [solve,h] using answer
  | some c =>
    have equal : c = b := Bool.eq_iff_iff.mpr
      ((decide_sound h).trans ((core_pinned q).trans (decide_sound answer).symm))
    simp [solve,h,equal]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Pivot
