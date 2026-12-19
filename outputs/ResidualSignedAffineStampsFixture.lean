import ResidualSignedAffineStampsNative

namespace CanonicalResidual.SignedAffineStamps.Fixture

open Cslib.Logic.PL Cslib.Complexity

def cycle (b : Bool) : XORSAT.System :=
  [⟨[0,2,3],b⟩,⟨[1,4,5],false⟩,⟨[2,4,6],false⟩,⟨[3,5,6],false⟩]

private def inferred (f : XORSAT.System) : CNF Nat := forest (analyze f).2

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

theorem one_star_edge (b : Bool) : inferred (cycle b) = ProjectionWidth.CommonQuotient.rows 1 0 b := by
  cases b <;> decide +kernel

theorem each_equation_needed (b : Bool) :
    (List.range 4).all (fun i => (inferred ((cycle b).eraseIdx i)).isEmpty) = true := by
  cases b <;> decide +kernel

theorem constant_detected : inferred [⟨[15],true⟩] = [[(15,true)]] := by
  decide +kernel

end CanonicalResidual.SignedAffineStamps.Fixture
