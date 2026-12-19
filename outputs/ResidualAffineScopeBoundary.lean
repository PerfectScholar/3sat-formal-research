import ResidualAffineScopes

/-! A certified equality can be missed by the scope proposer even at depth zero. -/
namespace CanonicalResidual.AffineScopes

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (assumptions)

def hidden : CNF Nat :=
  [[(0,false),(2,true),(3,true)],[(2,false),(1,true)],[(3,false),(1,true)],
   [(1,false),(4,true),(5,true)],[(4,false),(0,true)],[(5,false),(0,true)]]

def hiddenEquality : AffineEquation Nat := ⟨[0,1],false⟩

theorem hidden_equality_depth_zero :
    (clauses hiddenEquality.vars hiddenEquality.rhs).all
      (fun r => Probe.scan 0 (assumptions r ++ hidden)) = true := by decide

theorem hidden_equality_certified : checked hidden hiddenEquality = true := by decide

theorem hidden_equality_missing : hiddenEquality ∉ extract hidden := by
  have missing : hiddenEquality.vars ∉ supports hidden := by decide
  exact fun h => missing (mem_extract.mp h).1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem hidden_extraction : extract hidden = [⟨[],false⟩,⟨[1,1],false⟩,⟨[0,0],false⟩] := by
  decide

theorem hidden_every_model {a : Nat → Bool} (h : hidden.eval a = true) : a 0 = a 1 := by
  have parity := checked_holds h hidden_equality_certified
  change a 0 + (a 1 + 0) = false at parity
  cases h0 : a 0 <;> cases h1 : a 1 <;> simp_all [Bool.add_eq_xor]

end CanonicalResidual.AffineScopes

#print axioms CanonicalResidual.AffineScopes.hidden_equality_depth_zero
#print axioms CanonicalResidual.AffineScopes.hidden_extraction
#print axioms CanonicalResidual.AffineScopes.hidden_every_model
