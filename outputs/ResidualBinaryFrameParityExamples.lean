import ResidualBinaryFrameParityNative

namespace CanonicalResidual.BinaryFrameMonomials.Examples

open Cslib.Logic.PL Cslib.Complexity

private def board : XORSAT.System := [⟨[0,1,2],true⟩,⟨[3,4,5],true⟩]

private def pairs : CNF Nat :=
  ([0,1,2] : List Nat).flatMap fun x => ([3,4,5] : List Nat).map fun y => [(x,false),(y,false)]

set_option maxHeartbeats 1800000 in
theorem two_independent_parities_decided :
    AffineFrameRankOne.rankSolve (board,pairs) = none ∧
    AffineFrameRankOne.rankSolve (board,pairs.take 8) = none ∧
    solveCap 2 (board,pairs) = some false ∧ solveCap 2 (board,pairs.take 8) = some true := by
  decide +kernel

private def withGateRows (f : CNF Nat) : CNF Nat :=
  AffineCertificate.rows (0,1,2,true) ++ AffineCertificate.rows (3,4,5,true) ++ f

set_option maxHeartbeats 2000000 in
theorem raw_entry_cross_exclusions :
    decideCNF 2 (withGateRows pairs) = some false ∧
      decideCNF 2 (withGateRows (pairs.take 8)) = some true := by
  decide +kernel

private theorem product_length (p q : Polynomial) : (multiply p q).length = p.length * q.length := by
  induction p with
  | nil => simp [multiply]
  | cons m rest =>
    simp [multiply,List.length_flatMap,Nat.succ_mul,Nat.add_comm]

theorem repeated_equation_expands (k : Nat) :
    (product k [] (List.replicate k (⟨[0,1],true⟩ : Eqn))).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,product,product_length,List.headD_cons,List.tail_cons,ih,pow_succ]
    have size : (linear [] ⟨[0,1],true⟩).length = 2 := rfl
    rw [size,Nat.mul_comm]

end CanonicalResidual.BinaryFrameMonomials.Examples
