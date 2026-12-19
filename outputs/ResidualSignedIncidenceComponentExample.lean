import ResidualSignedIncidenceComponent

namespace CanonicalResidual.TwoTerminal.SignedIncidence.Component

open Cslib.Logic.PL

def forcedPair : CNF Nat := [[(0,true),(1,true)],[(0,false),(2,false)]]

private theorem pairConnected : Connected forcedPair [0] := by
  intro r hr s hs
  simp [forcedPair] at hr hs
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
  · exact .refl
  · exact .single ⟨by simp [forcedPair],by simp [forcedPair],(0,false),by simp,by simp,by simp⟩
  · exact .single ⟨by simp [forcedPair],by simp [forcedPair],(0,true),by simp,by simp,by simp⟩
  · exact .refl

theorem pairProjection : project forcedPair [0] = [[(1,true),(2,false)]] := by
  decide +kernel

theorem pairExact (a : Nat → Bool) :
    Clause.eval a [(1,true),(2,false)] = true ↔
      ∃ b : Nat → Bool,(∀ v ≠ 0,b v = a v) ∧ forcedPair.eval b = true := by
  have insideEq : inside forcedPair = [0] := by decide +kernel
  have owners : ConsistentOwners forcedPair [0] := by
    rw [← insideEq]
    exact owners_of_subset (fun _ h => h)
  have result := project_exact owners pairConnected a
  rw [pairProjection] at result
  simpa [CNF.eval_cons,CNF.eval_nil] using result

end CanonicalResidual.TwoTerminal.SignedIncidence.Component
