import ResidualPhaseAffineViewsEval

namespace CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture

open Cslib.Logic.PL Cslib.Complexity

def signedState : MixedAffine.State :=
  ([⟨[0,1],true⟩], MixedAffine.fromCNF [[(0,true),(2,true)]])

def signedOut : State :=
  ([(0,⟨[0,1],true⟩)], ([],signedState.2))

theorem old_guard_refuses : MixedAffine.project (signedState,[0]) = none := by decide +kernel

theorem signed_projects : project (signedState,[0]) = some signedOut := by rfl

def chain : MixedAffine.State :=
  ([⟨[0,1],false⟩,⟨[1,2,3],false⟩], MixedAffine.fromCNF [[(0,false)]])

def chainOut : State :=
  ([(1,⟨[1,2,3],false⟩),(0,⟨[0,1],false⟩)], ([],chain.2))

theorem chain_projects : project (chain,[0,1]) = some chainOut := by rfl

def visibleAssignment (x y : Bool) (v : Nat) : Bool := if v = 2 then x else if v = 3 then y else false

theorem chain_value (x y : Bool) :
    (AffineRows.test chainOut.2.1 (visibleAssignment x y) &&
      eval chainOut.2.2 (lift chainOut.1 (visibleAssignment x y))) = (x == y) := by
  cases x <;> cases y <;> decide +kernel

theorem no_pivot : project (chain,[4]) = none := by decide +kernel

def ordinary : CNF Nat := [[(0,true),(3,true)]]

def mixedGate : Split := MixedAffine.fromCNF (AffineCertificate.rows (0,1,2,false) ++ ordinary)

theorem previous_transform_refuses : MixedAffine.transform (mixedGate,[0]) = none := by decide +kernel

def mixedGateOut : State := ([(0,⟨[0,1,2],false⟩)],([], MixedAffine.fromCNF ordinary))

theorem gate_projects : transform (mixedGate,[0]) = some mixedGateOut := by rfl

def gateAssignment (x y z : Bool) (v : Nat) : Bool :=
  if v = 1 then x else if v = 2 then y else if v = 3 then z else false

theorem gate_value (x y z : Bool) : eval mixedGateOut.2.2
    (lift mixedGateOut.1 (gateAssignment x y z)) = (Bool.xor x y || z) := by
  cases x <;> cases y <;> cases z <;> decide +kernel

def gateSamples (x y z : Bool) : List Nat :=
  (if x then [1] else []) ++ (if y then [2] else []) ++ (if z then [3] else [])

theorem gate_value_with_extra_header (x y z : Bool) :
    evaluate (attachHeader mixedGateOut [[(0,false)]],gateSamples x y z) = ((x == y) && z) := by
  cases x <;> cases y <;> cases z <;> decide +kernel

end CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture.signed_projects
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture.chain_projects
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture.chain_value
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture.gate_projects
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture.gate_value
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.AffineViews.Fixture.gate_value_with_extra_header
