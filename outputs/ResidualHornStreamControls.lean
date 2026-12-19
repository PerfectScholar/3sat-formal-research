import ResidualHornStreamCosts

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Sublinear (TimedOn HornPromise)
open RawParity (rawParameter fromClique)

set_option maxHeartbeats 2150000
set_option maxRecDepth 17500

/-- On the Horn promise the searched row count is at most the designated
parameter, so the same machine gives a uniform linear exponent. -/
theorem horn_promise_upper :
    ∃ D : Nat, TimedOn encCNF HornPromise ThreeSAT rawParameter
      (fun r => (2 : ℝ) ^ (D*(r+1))) (fun r => (D*(r+1) : Nat)) := by
  obtain ⟨D,fast⟩ := run_inO
  refine ⟨D,fun f => (run f).getD false,_,_,ComputableInO.optionGetD false fast,fun f promised => ?_⟩
  obtain ⟨total,rows⟩ := horn_promise_total promised.2
  constructor
  · cases h : run f with
    | none => simp [h] at total
    | some b =>
      exact (and_iff_right promised.1).trans (by simpa [h] using (run_exact h).symm)
  · let L := (encCNF f).length
    let E := D*(rawParameter f+1)
    have lifted : (L+2)^(D*(chosenRows f+1)) ≤ (2*(L+1))^E := by
      calc
        _ ≤ (L+2)^E := Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ rows))
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    change (((L+2)^(D*(chosenRows f+1)) : Nat) : ℝ) ≤ (2 : ℝ)^E * ((L : ℝ)+1)^(E : ℝ)
    rw [Real.rpow_natCast,← mul_pow]
    exact_mod_cast lifted

private def graphSAT : CliqueInstance := ⟨⟨[5,9],[]⟩,1⟩
private def graphUNSAT : CliqueInstance := ⟨⟨[5],[]⟩,2⟩

theorem stream_controls :
    decode [5,9] 2 7 = [9] ∧ decode [5,9] 2 5 = [9] ∧
    chosenRows (fromClique graphSAT) = 1 ∧ chosenRows (fromClique graphUNSAT) = 2 ∧
    run (fromClique graphSAT) = some true ∧ run (fromClique graphUNSAT) = some false := by
  decide +kernel

private def immediateRefutation : CNF Nat := [[(1,true)],[(1,false)]]

theorem zero_row_controls :
    run [] = some true ∧ chosenRows [] = 0 ∧
    run immediateRefutation = some false ∧ chosenRows immediateRefutation = 0 := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.Stream
