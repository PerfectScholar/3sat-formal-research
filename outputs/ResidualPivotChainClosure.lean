import ResidualBoundedPivotRelation
import ResidualNAEChainSaturate

/-! Rescan both reductions after any replacement. -/
namespace CanonicalResidual.PivotChainClosure

open Cslib.Logic.PL
open NAEChain.Rewrite (locate potential fuel potential_le_fuel namesBelow nameFactor)

abbrev Stage := NAEChain.Rewrite.SweepState

def fixed (f : CNF Nat) : Prop := BoundedPivot.pick f = none ∧ locate f = none

def advance (s : Stage) : Stage :=
  if s.1 then s else
    (BoundedPivot.pick s.2).elim (NAEChain.Rewrite.advance s)
      (fun v => (false, BoundedPivot.output (s.2,v)))

def step (f : CNF Nat) : CNF Nat := (advance (false,f)).2

theorem step_pivot {f : CNF Nat} {v : Nat} (h : BoundedPivot.pick f = some v) :
    step f = BoundedPivot.reduce f := by
  simp [step, advance, h, BoundedPivot.reduce]

theorem step_chain {f : CNF Nat} (h : BoundedPivot.pick f = none) :
    step f = NAEChain.Rewrite.rewrite f := by
  cases found : locate f <;> simp [step, advance, h, NAEChain.Rewrite.advance,
    NAEChain.Rewrite.rewrite, found]

theorem step_of_fixed {f : CNF Nat} (h : fixed f) : step f = f := by
  rw [step_chain h.1]
  simp [NAEChain.Rewrite.rewrite, h.2]

theorem step_decreases {f : CNF Nat} (h : ¬ fixed f) : potential (step f) < potential f := by
  cases first : BoundedPivot.pick f with
  | none =>
    rw [step_chain first]
    cases second : locate f with
    | none => exact (h ⟨first,second⟩).elim
    | some c => exact NAEChain.Rewrite.rewrite_decreases second
  | some v =>
    rw [step_pivot first]
    have rows := BoundedPivot.reduce_decreases first
    have sub : NAEChain.Rewrite.active (BoundedPivot.reduce f) ⊆ NAEChain.Rewrite.active f :=
      fun _ hv => List.mem_toFinset.mpr (BoundedPivot.reduce_vars f (List.mem_toFinset.mp hv))
    have count := Finset.card_le_card sub
    unfold potential
    omega

theorem step_potential (f : CNF Nat) : potential (step f) ≤ potential f := by
  by_cases stopped : fixed f
  · rw [step_of_fixed stopped]
  · exact (step_decreases stopped).le

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases picked : BoundedPivot.pick f with
  | none => rw [step_chain picked, NAEChain.Rewrite.rewrite_sat]
  | some v => rw [step_pivot picked, BoundedPivot.reduce_sat]

theorem step_rows {f : CNF Nat} {r : Clause Nat} (hr : r ∈ step f) : r ∈ f ∨ r.length ≤ 3 := by
  cases picked : BoundedPivot.pick f with
  | none =>
    rw [step_chain picked] at hr
    exact NAEChain.Rewrite.rewrite_row_cases hr
  | some v =>
    rw [step_pivot picked] at hr
    exact BoundedPivot.reduce_row_cases hr

theorem step_names (f : CNF Nat) {m w N : Nat} (positive : 0 < N)
    (rows : f.length ≤ m) (width : ∀ r ∈ f, r.length ≤ w) (names : namesBelow f N) :
    namesBelow (step f) (nameFactor m w * N) := by
  cases picked : BoundedPivot.pick f with
  | none =>
    rw [step_chain picked]
    exact NAEChain.Rewrite.rewrite_names_below f positive rows width names
  | some v =>
    rw [step_pivot picked]
    have one : 1 ≤ nameFactor m w := by unfold nameFactor; omega
    have grows : N ≤ nameFactor m w * N := by simpa using Nat.mul_le_mul_right N one
    exact fun u hu => (names u (BoundedPivot.reduce_vars f hu)).trans_le grows

theorem advance_potential (s : Stage) : potential (advance s).2 ≤ potential s.2 := by
  rcases s with ⟨flag,f⟩
  cases flag
  · exact step_potential f
  · simp [advance]

theorem advance_rows {s : Stage} {r : Clause Nat} (hr : r ∈ (advance s).2) :
    r ∈ s.2 ∨ r.length ≤ 3 := by
  rcases s with ⟨flag,f⟩
  cases flag
  · exact step_rows hr
  · exact Or.inl (by simpa [advance] using hr)

theorem advance_names (s : Stage) {m w N : Nat} (positive : 0 < N)
    (rows : s.2.length ≤ m) (width : ∀ r ∈ s.2, r.length ≤ w) (names : namesBelow s.2 N) :
    namesBelow (advance s).2 (nameFactor m w * N) := by
  rcases s with ⟨flag,f⟩
  cases flag
  · exact step_names f positive rows width names
  · have one : 1 ≤ nameFactor m w := by unfold nameFactor; omega
    have grows : N ≤ nameFactor m w * N := by simpa using Nat.mul_le_mul_right N one
    exact fun u hu => (names u (by simpa [advance] using hu)).trans_le grows

def finishedSound (s : Stage) : Prop := s.1 = true → fixed s.2

theorem advance_sound {s : Stage} (h : finishedSound s) : finishedSound (advance s) := by
  rcases s with ⟨flag,f⟩
  cases flag
  · cases first : BoundedPivot.pick f
    · cases second : locate f <;> simp [advance, NAEChain.Rewrite.advance,
        first, second, finishedSound, fixed]
    · simp [advance, first, finishedSound]
  · simpa [advance] using h

theorem advance_formula {s : Stage} (h : finishedSound s) : (advance s).2 = step s.2 := by
  rcases s with ⟨flag,f⟩
  cases flag
  · rfl
  · simp [advance, step_of_fixed (h rfl)]

private theorem trace (f : CNF Nat) (n : Nat) :
    finishedSound (advance^[n] (false,f)) ∧ (advance^[n] (false,f)).2 = step^[n] f := by
  induction n with
  | zero => exact ⟨by simp [finishedSound],rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨advance_sound ih.1, (advance_formula ih.1).trans (congrArg step ih.2)⟩

private theorem iterate_of_fixed {f : CNF Nat} (h : fixed f) (n : Nat) : step^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, step_of_fixed h]

theorem iterate_fixed (n : Nat) (f : CNF Nat) (enough : potential f ≤ n) :
    fixed (step^[n] f) := by
  induction n generalizing f with
  | zero =>
    by_contra h
    have smaller := step_decreases (f := f) h
    omega
  | succ n ih =>
    by_cases h : fixed f
    · rwa [iterate_of_fixed h]
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have smaller := step_decreases h; omega)

def prepareState (f : CNF Nat) : Stage := advance^[fuel f+1] (false,f)

def prepare (f : CNF Nat) : CNF Nat := (prepareState f).2

theorem prepare_done (f : CNF Nat) : (prepareState f).1 = true := by
  rw [prepareState, Function.iterate_succ_apply']
  let current := advance^[fuel f] (false,f)
  change (advance current).1 = true
  have h : fixed current.2 := by
    rw [(trace f _).2]
    exact iterate_fixed _ _ (potential_le_fuel f)
  by_cases done : current.1 = true <;>
    simp [advance, NAEChain.Rewrite.advance, done, h.1, h.2]

theorem prepare_fixed (f : CNF Nat) : fixed (prepare f) :=
  (trace f _).1 (prepare_done f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  rw [prepare, prepareState, (trace f _).2]
  generalize (fuel f+1) = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', step_sat, ih]

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ prepare f, r.length ≤ 3 := by
  rw [prepare, prepareState, (trace f _).2]
  generalize (fuel f+1) = n
  induction n with
  | zero => exact width
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro r hr
    exact (step_rows hr).elim (ih r) id

end CanonicalResidual.PivotChainClosure

#print axioms CanonicalResidual.PivotChainClosure.step_decreases
#print axioms CanonicalResidual.PivotChainClosure.prepare_done
#print axioms CanonicalResidual.PivotChainClosure.prepare_fixed
#print axioms CanonicalResidual.PivotChainClosure.prepare_sat
#print axioms CanonicalResidual.PivotChainClosure.prepare_width
