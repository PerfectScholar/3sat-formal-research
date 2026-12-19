import ResidualBinaryClauseMinimumScan
import ResidualAffineSignalExteriorSupportCliquePeelEntry

namespace CanonicalResidual.BinaryClauseMinimum

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Entry (short)

def background (f : CNF Nat) : CNF Nat := f.filter short

theorem background_thin (f : CNF Nat) : ∀ r ∈ background f,r.length ≤ 2 := by
  intro r used
  have hit := (List.mem_filter.mp used).2
  simpa [short] using hit

def emit (o : Oracle) (r : Row) : CNF Nat :=
  if short r then [r] else if discard (o,r) then [] else [trim o r]

def pass (f : CNF Nat) : CNF Nat := f.flatMap (emit (build (background f)))

private theorem emit_relative {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (r : Row)
    (a : Nat → Bool) (base : f.eval a = true) :
    (∀ s ∈ emit (build f) r,Clause.eval a s = true) ↔ Clause.eval a r = true := by
  cases shortRow : short r
  · cases no : discard (build f,r)
    · simpa only [emit,shortRow,no,Bool.false_eq_true,ite_false,List.mem_singleton,forall_eq] using trim_relative thin r a base
    · have yes : Clause.eval a r = true := Bool.eq_true_of_not_eq_false (fun off =>
        ((discard_exact thin r).mp no) ((falsifiable_iff f r).mpr ⟨a,base,off⟩))
      simp [emit,shortRow,no,yes]
  · simp [emit,shortRow]

theorem pass_eval (f : CNF Nat) (a : Nat → Bool) : (pass f).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  have inputSub : background f ⊆ f := fun _ h => (List.mem_filter.mp h).1
  have outputSub : background f ⊆ pass f := by
    intro r used
    obtain ⟨prior,retained⟩ := List.mem_filter.mp used
    exact List.mem_flatMap.mpr ⟨r,prior,by simp [emit,retained]⟩
  constructor
  · intro accepted r row
    have base : (background f).eval a = true := (CNF.eval_eq_true_iff _ _).mpr (fun s h => accepted s (outputSub h))
    exact (emit_relative (background_thin f) r a base).mp (fun s h =>
      accepted s (List.mem_flatMap.mpr ⟨r,row,h⟩))
  · intro accepted s selected
    have base : (background f).eval a = true := (CNF.eval_eq_true_iff _ _).mpr (fun r h => accepted r (inputSub h))
    obtain ⟨r,original,hit⟩ := List.mem_flatMap.mp selected
    exact (emit_relative (background_thin f) r a base).mpr (accepted r original) s hit

theorem emit_shape (o : Oracle) (r : Row) : emit o r = [] ∨ ∃ s,emit o r = [s] ∧ s.Sublist r := by
  unfold emit
  split
  · exact .inr ⟨r,rfl,List.Sublist.refl _⟩
  · split
    · exact .inl rfl
    · exact .inr ⟨trim o r,rfl,trim_sublist o r⟩

def mass (f : CNF Nat) : Nat := f.length + f.flatten.length

private theorem mass_append (f g : CNF Nat) : mass (f ++ g) = mass f + mass g := by
  simp only [mass,List.length_append,List.flatten_append]
  omega

private theorem mass_single (r : Row) : mass ([r] : CNF Nat) = 1 + r.length := by
  simp [mass]

private theorem replace_budget (o : Oracle) (f : CNF Nat) :
    mass (f.flatMap (emit o)) ≤ mass f ∧ (mass (f.flatMap (emit o)) = mass f → f.flatMap (emit o) = f) := by
  induction f with
  | nil => simp
  | cons r rs ih =>
    have inputMass : mass (r :: rs) = 1 + r.length + mass rs := by
      change mass ([r] ++ rs) = _
      rw [mass_append,mass_single]
    rw [List.flatMap_cons,mass_append,inputMass]
    rcases emit_shape o r with empty | ⟨s,one,sub⟩
    · rw [empty]
      change 0 + mass (rs.flatMap (emit o)) ≤ _ ∧ (0 + mass (rs.flatMap (emit o)) = _ → _)
      have tail := ih.1
      exact ⟨by omega,fun eq => by omega⟩
    · rw [one,mass_single]
      have head := sub.length_le
      have tail := ih.1
      refine ⟨by omega,fun eq => ?_⟩
      rw [sub.eq_of_length_le (by omega),ih.2 (by omega)]
      rfl

theorem pass_mass (f : CNF Nat) : mass (pass f) ≤ mass f := (replace_budget _ f).1

theorem pass_decreases {f : CNF Nat} (changed : pass f ≠ f) : mass (pass f) < mass f :=
  lt_of_le_of_ne (pass_mass f) fun same => changed ((replace_budget _ f).2 same)

def close (f : CNF Nat) : CNF Nat := pass^[mass f] f

theorem iterate_eval (n : Nat) (f : CNF Nat) (a : Nat → Bool) : (pass^[n] f).eval a = true ↔ f.eval a = true := by
  induction n generalizing f with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (pass_eval f a)

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (iterate_eval (mass f) f)

private theorem stable_of_fuel (n : Nat) (f : CNF Nat) (enough : mass f ≤ n) :
    pass (pass^[n] f) = pass^[n] f := by
  induction n generalizing f with
  | zero =>
    by_contra changed
    have smaller := pass_decreases (f := f) changed
    omega
  | succ n ih =>
    by_cases fixed : pass f = f
    · simpa only [Function.iterate_fixed fixed] using fixed
    · have smaller := pass_decreases fixed
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (f : CNF Nat) : pass (close f) = close f := stable_of_fuel _ _ le_rfl

end CanonicalResidual.BinaryClauseMinimum
