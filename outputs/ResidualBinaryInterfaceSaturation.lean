import ResidualBinaryInterface
import ResidualPivotChainClosure

/-! Repeat the earlier moves and exact binary-interface projection under one potential. -/
namespace CanonicalResidual.BinaryInterface

open Cslib.Logic.PL
open NAEChain.Rewrite (potential active)

theorem step_rows {f : CNF Nat} {r : Clause Nat} (hr : r ∈ step f) :
    r ∈ f ∨ r.length ≤ 2 := by
  cases found : locate f with
  | none => exact Or.inl (by simpa [step,found] using hr)
  | some q => exact replace_rows (by simpa [step,found] using hr : r ∈ replace f q)

theorem step_vars (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  intro v hv
  cases found : locate f with
  | none => simpa [step,found] using hv
  | some q =>
    have sub := Finset.ssubset_iff_subset_ne.mp (step_progress found).1
    exact List.mem_toFinset.mp (sub.1 (List.mem_toFinset.mpr hv))

theorem step_decreases {f : CNF Nat} {q : TwoTerminal.Region} (found : locate f = some q) :
    potential (step f) < potential f := by
  obtain ⟨sub,rows⟩ := step_progress found
  have count : (active (step f)).card < (active f).card := Finset.card_lt_card sub
  unfold potential
  omega

theorem step_potential (f : CNF Nat) : potential (step f) ≤ potential f := by
  cases found : locate f with
  | none => simp [step,found]
  | some q => exact (step_decreases found).le

end CanonicalResidual.BinaryInterface

namespace CanonicalResidual.BinaryInterfaceSaturation

open Cslib.Logic.PL
open NAEChain.Rewrite (potential fuel potential_le_fuel namesBelow nameFactor)

abbrev Stage := PivotChainClosure.Stage

def fixed (f : CNF Nat) : Prop := PivotChainClosure.fixed f ∧ BinaryInterface.locate f = none

def advance (s : Stage) : Stage :=
  if s.1 then s else
    let earlier := PivotChainClosure.advance s
    if earlier.1 then
      (BinaryInterface.locate s.2).elim (true,s.2) (fun q => (false,BinaryInterface.replace s.2 q))
    else earlier

def step (f : CNF Nat) : CNF Nat := (advance (false,f)).2

private theorem earlier_done (f : CNF Nat) :
    (PivotChainClosure.advance (false,f)).1 = true ↔ PivotChainClosure.fixed f := by
  cases hp : BoundedPivot.pick f <;> cases hc : NAEChain.Rewrite.locate f <;>
    simp [PivotChainClosure.advance,NAEChain.Rewrite.advance,PivotChainClosure.fixed,hp,hc]

private theorem step_when_fixed {f : CNF Nat} (h : PivotChainClosure.fixed f) :
    step f = BinaryInterface.step f := by
  have first := (earlier_done f).mpr h
  cases q : BinaryInterface.locate f <;> simp [step,advance,first,BinaryInterface.step,q]

private theorem step_when_moving {f : CNF Nat} (h : ¬ PivotChainClosure.fixed f) :
    step f = PivotChainClosure.step f := by
  have first : (PivotChainClosure.advance (false,f)).1 ≠ true := fun yes => h ((earlier_done f).mp yes)
  simp [step,advance,first,PivotChainClosure.step]

theorem step_of_fixed {f : CNF Nat} (h : fixed f) : step f = f := by
  rw [step_when_fixed h.1]
  simp [BinaryInterface.step,h.2]

theorem step_decreases {f : CNF Nat} (h : ¬ fixed f) : potential (step f) < potential f := by
  by_cases older : PivotChainClosure.fixed f
  · rw [step_when_fixed older]
    cases found : BinaryInterface.locate f with
    | none => exact (h ⟨older,found⟩).elim
    | some q => exact BinaryInterface.step_decreases found
  · rw [step_when_moving older]
    exact PivotChainClosure.step_decreases older

theorem step_potential (f : CNF Nat) : potential (step f) ≤ potential f := by
  by_cases all : fixed f
  · rw [step_of_fixed all]
  · exact (step_decreases all).le

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases older : PivotChainClosure.fixed f
  · rw [step_when_fixed older, BinaryInterface.step_sat]
  · rw [step_when_moving older, PivotChainClosure.step_sat]

theorem step_rows {f : CNF Nat} {r : Clause Nat} (hr : r ∈ step f) : r ∈ f ∨ r.length ≤ 3 := by
  by_cases older : PivotChainClosure.fixed f
  · rw [step_when_fixed older] at hr
    exact (BinaryInterface.step_rows hr).imp id (fun size => size.trans (by decide))
  · rw [step_when_moving older] at hr
    exact PivotChainClosure.step_rows hr

theorem advance_potential (s : Stage) : potential (advance s).2 ≤ potential s.2 := by
  obtain ⟨flag,f⟩ := s
  cases flag
  · exact step_potential f
  · simp [advance]

theorem advance_rows {s : Stage} {r : Clause Nat} (hr : r ∈ (advance s).2) :
    r ∈ s.2 ∨ r.length ≤ 3 := by
  obtain ⟨flag,f⟩ := s
  cases flag
  · exact step_rows hr
  · exact Or.inl (by simpa [advance] using hr)

theorem advance_names (s : Stage) {m w N : Nat} (positive : 0 < N)
    (rows : s.2.length ≤ m) (width : ∀ r ∈ s.2, r.length ≤ w) (names : namesBelow s.2 N) :
    namesBelow (advance s).2 (nameFactor m w * N) := by
  have one : 1 ≤ nameFactor m w := by unfold nameFactor; omega
  have grows : N ≤ nameFactor m w * N := by simpa using Nat.mul_le_mul_right N one
  obtain ⟨flag,f⟩ := s
  cases flag
  · change namesBelow (step f) _
    by_cases older : PivotChainClosure.fixed f
    · rw [step_when_fixed older]
      exact fun v used => (names v (BinaryInterface.step_vars f used)).trans_le grows
    · rw [step_when_moving older]
      exact PivotChainClosure.step_names f positive rows width names
  · exact fun v used => (names v (by simpa [advance] using used)).trans_le grows

def finishedSound (s : Stage) : Prop := s.1 = true → fixed s.2

theorem advance_finished (f : CNF Nat) : (advance (false,f)).1 = true ↔ fixed f := by
  by_cases older : PivotChainClosure.fixed f
  · have first := (earlier_done f).mpr older
    cases q : BinaryInterface.locate f <;> simp [advance,first,q,fixed,older]
  · have first : (PivotChainClosure.advance (false,f)).1 ≠ true := fun yes => older ((earlier_done f).mp yes)
    simp [advance,first,fixed,older]

private theorem advance_sound {s : Stage} (h : finishedSound s) : finishedSound (advance s) := by
  obtain ⟨flag,f⟩ := s
  cases flag
  · intro done
    have stable := (advance_finished f).mp done
    change fixed (step f)
    rwa [step_of_fixed stable]
  · simpa [advance] using h

private theorem advance_formula {s : Stage} (h : finishedSound s) : (advance s).2 = step s.2 := by
  obtain ⟨flag,f⟩ := s
  cases flag
  · rfl
  · simp [advance,step_of_fixed (h rfl)]

private theorem trace (f : CNF Nat) (n : Nat) :
    finishedSound (advance^[n] (false,f)) ∧ (advance^[n] (false,f)).2 = step^[n] f := by
  induction n with
  | zero => exact ⟨by simp [finishedSound],rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨advance_sound ih.1,(advance_formula ih.1).trans (congrArg step ih.2)⟩

private theorem iterate_of_fixed {f : CNF Nat} (h : fixed f) (n : Nat) : step^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,step_of_fixed h]

theorem iterate_fixed (n : Nat) (f : CNF Nat) (bound : potential f ≤ n) :
    fixed (step^[n] f) := by
  induction n generalizing f with
  | zero =>
    by_contra h
    have dec := step_decreases (f := f) h
    omega
  | succ n ih =>
    by_cases h : fixed f
    · rwa [iterate_of_fixed h]
    · rw [Function.iterate_succ_apply]
      exact ih _ (by have dec := step_decreases h; omega)

def prepareState (f : CNF Nat) : Stage := advance^[fuel f+1] (false,f)

def prepare (f : CNF Nat) : CNF Nat := (prepareState f).2

theorem prepare_done (f : CNF Nat) : (prepareState f).1 = true := by
  rw [prepareState,Function.iterate_succ_apply']
  let current := advance^[fuel f] (false,f)
  change (advance current).1 = true
  have stop : fixed current.2 := by
    rw [(trace f _).2]
    exact iterate_fixed _ _ (potential_le_fuel f)
  cases state : current with
  | mk done g =>
    cases done
    · exact (advance_finished _).mpr (by simpa [state] using stop)
    · rfl

theorem prepare_fixed (f : CNF Nat) : fixed (prepare f) :=
  (trace f _).1 (prepare_done f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  rw [prepare,prepareState,(trace f _).2]
  generalize (fuel f+1) = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]

theorem prepare_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ prepare f, r.length ≤ 3 := by
  rw [prepare,prepareState,(trace f _).2]
  generalize (fuel f+1) = n
  induction n with
  | zero => exact width
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun r hr => (step_rows hr).elim (ih r) id

end CanonicalResidual.BinaryInterfaceSaturation

#print axioms CanonicalResidual.BinaryInterfaceSaturation.step_decreases
#print axioms CanonicalResidual.BinaryInterfaceSaturation.prepare_fixed
#print axioms CanonicalResidual.BinaryInterfaceSaturation.prepare_sat
#print axioms CanonicalResidual.BinaryInterfaceSaturation.prepare_width
