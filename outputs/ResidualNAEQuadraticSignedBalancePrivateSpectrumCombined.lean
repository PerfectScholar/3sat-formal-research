import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePairScope
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyAffineEntry
import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyAffineScope

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open TallyBank.Closure (rank)
set_option maxHeartbeats 1800000

/-- Each nontrivial choice removes a nonlinear row or a coefficient slot.
    First transfer exact parity rows to the affine system, then try local
    private projection, then search for a proportional block of two rows. -/
def step (cap : Nat) (s : TallyState) : TallyState :=
  let affine := TallyAffine.reduce cap s
  if rank affine.2<rank s.2 then affine
  else
    let privatePass := TallyBank.Closure.tick cap s
    if rank privatePass.2<rank s.2 then privatePass
    else (Bundle.Pair.choose cap s).getD s

theorem step_cases (cap : Nat) (s : TallyState) :
    step cap s=TallyAffine.reduce cap s ∨ step cap s=TallyBank.Closure.tick cap s ∨
      Bundle.Pair.choose cap s=some (step cap s) ∨ step cap s=s := by
  unfold step
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · cases h : Bundle.Pair.choose cap s with
      | none => exact Or.inr (Or.inr (Or.inr rfl))
      | some p => exact Or.inr (Or.inr (Or.inl rfl))

theorem step_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (step cap s) := by
  rcases step_cases cap s with h|h|h|h
  · rw [h]; exact TallyAffine.reduce_valid cap s valid
  · rw [h]; exact TallyBank.Closure.tick_valid cap s valid
  · exact Bundle.Pair.choose_valid cap s _ valid h
  · rwa [h]

theorem step_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models (step cap s) a)↔∃ a,Direction.Models s a := by
  rcases step_cases cap s with h|h|h|h
  · rw [h]; exact exists_congr (TallyAffine.reduce_exact cap s valid)
  · rw [h]; exact TallyBank.Closure.tick_exact cap s valid
  · exact Bundle.Pair.choose_exact cap s _ valid h
  · rw [h]

theorem step_progress (cap : Nat) (s : TallyState) (changed : step cap s≠s) : rank (step cap s).2<rank s.2 := by
  unfold step at changed ⊢
  dsimp only at changed ⊢
  by_cases aff : rank (TallyAffine.reduce cap s).2<rank s.2
  · simp [aff]
  · simp only [ite_eq_right aff] at changed ⊢
    by_cases loc : rank (TallyBank.Closure.tick cap s).2<rank s.2
    · simp [loc]
    · simp only [ite_eq_right loc] at changed ⊢
      cases hit : Bundle.Pair.choose cap s with
      | none => exact (changed (by rw [hit]; rfl)).elim
      | some out =>
        exact Bundle.Pair.choose_decreases cap s out hit

theorem step_rank (cap : Nat) (s : TallyState) : rank (step cap s).2≤rank s.2 := by
  by_cases h : step cap s=s
  · rw [h]
  · exact (step_progress cap s h).le

theorem fixed_after (cap n : Nat) (s : TallyState) (room : rank s.2<n) :
    step cap ((step cap)^[n] s)=(step cap)^[n] s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases fixed : step cap s=s
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · have drop := step_progress cap s fixed
      rw [Function.iterate_succ_apply]
      exact ih (step cap s) (by omega)

theorem iterate_valid (cap n : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap ((step cap)^[n] s) := by
  induction n with
  | zero => exact valid
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_valid _ _ ih

theorem iterate_exact (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models ((step cap)^[n] s) a)↔∃ a,Direction.Models s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_exact _ _ (iterate_valid cap n s valid)).trans ih

def close (cap : Nat) (s : TallyState) : TallyState := (step cap)^[rank s.2+1] s

theorem close_fixed (cap : Nat) (s : TallyState) : step cap (close cap s)=close cap s :=
  fixed_after cap _ s (by omega)

theorem close_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) :
    (∃ a,Direction.Models (close cap s) a)↔∃ a,Direction.Models s a := iterate_exact cap _ s valid

theorem fixed_excludes (cap : Nat) (s : TallyState) (fixed : step cap s=s) :
    (∀ r∈s.2,TallyAffine.classify cap r=none) ∧
    (∀ r∈s.2,TallyBank.hiddenNames s r=[]) ∧ Bundle.Pair.choose cap s=none := by
  have noAffine : ¬rank (TallyAffine.reduce cap s).2<rank s.2 := by
    intro smaller
    have eq : step cap s=TallyAffine.reduce cap s := by simp [step,smaller]
    rw [←eq,fixed] at smaller
    exact (Nat.lt_irrefl _ smaller)
  have noLocal : ¬rank (TallyBank.Closure.tick cap s).2<rank s.2 := by
    intro smaller
    have eq : step cap s=TallyBank.Closure.tick cap s := by simp [step,noAffine,smaller]
    rw [←eq,fixed] at smaller
    exact (Nat.lt_irrefl _ smaller)
  refine ⟨?_,?_,?_⟩
  · intro r rm
    cases found : TallyAffine.classify cap r with
    | none => rfl
    | some e => exact (noAffine (TallyAffine.recognized_decreases cap s r rm e found)).elim
  · intro r rm
    by_contra hidden
    have smaller := TallyBank.Closure.private_decreases cap s r rm hidden
    have eq : TallyBank.Closure.tick cap s=TallyBank.step cap s := by simp [TallyBank.Closure.tick,smaller]
    exact noLocal (by rw [eq]; exact smaller)
  · cases h : Bundle.Pair.choose cap s with
    | none => rfl
    | some out =>
      have eq : step cap s=out := by simp [step,noAffine,noLocal,h]
      have smaller := Bundle.Pair.choose_decreases cap s out h
      rw [←eq,fixed] at smaller
      exact (Nat.lt_irrefl _ smaller).elim

theorem close_excludes (cap : Nat) (s : TallyState) :
    (∀ r∈(close cap s).2,TallyAffine.classify cap r=none) ∧
    (∀ r∈(close cap s).2,TallyBank.hiddenNames (close cap s) r=[]) ∧
      Bundle.Pair.choose cap (close cap s)=none := fixed_excludes _ _ (close_fixed cap s)

#print axioms step_exact
#print axioms step_progress
#print axioms close_exact
#print axioms close_excludes

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Combined
