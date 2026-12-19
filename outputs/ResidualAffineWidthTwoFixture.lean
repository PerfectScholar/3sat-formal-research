import ResidualAffineHornRecovered

namespace CanonicalResidual.PhaseJoin.AffineWidthTwo.Fixture

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor.AffineHorn

def wide : Equations := [⟨[0,1,2,3],false⟩,⟨[2,3,4,5],false⟩,⟨[0,1,2,3,4,5],false⟩]

def allHidden : Query := ((wide,[[(0,false),(2,true)],[(2,false),(4,true)]]),[0,1,2,3,4,5])

theorem syntax_refuses : evaluate (allHidden,[]) = none := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem wide_recovered : evaluateRecovered (allHidden,[]) = some true := by decide +kernel

def originalCNF : CNF Nat := AffineCertificate.rows (0,1,2,false) ++ AffineCertificate.rows (0,1,3,false) ++
  [[(2,false)],[(3,true),(4,true)]]

def source : Cofactor.HornBlock.Query := (originalCNF,[0,1,2,3])

theorem source_syntax_refuses : evaluateCNF (source,[4]) = none := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem source_recovered (b : Bool) : evaluateCNFRecovered (source,if b then [4] else []) = some b := by
  cases b <;> decide +kernel

def ternary : Query := (([⟨[0,1,2],false⟩],[]),[0,1,2])

theorem genuine_ternary_refuses : evaluateRecovered (ternary,[]) = none := by decide +kernel

def inconsistent : Query := (([⟨[0,1,2],false⟩,⟨[0,1,2],true⟩],[]),[0,1,2])

theorem contradiction_decided : evaluateRecovered (inconsistent,[]) = some false := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineWidthTwo.Fixture

#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.Fixture.wide_recovered
#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.Fixture.source_recovered
#print axioms CanonicalResidual.PhaseJoin.AffineWidthTwo.Fixture.genuine_ternary_refuses
