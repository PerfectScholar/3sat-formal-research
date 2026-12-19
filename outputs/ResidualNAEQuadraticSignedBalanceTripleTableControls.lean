import ResidualNAEQuadraticSignedBalanceTripleTable

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleTable.Controls

open Cslib.Logic.PL
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
set_option maxHeartbeats 6000000

def threeAllowed : Mask := (false,true,true,true)

theorem one_ternary : canonical threeAllowed=some [[(0,true),(1,true),(2,true)]] := by decide +kernel

theorem affine_line : canonical (true,false,false,true)=some [ModFour.pinRow ((1,2),false)] := by decide +kernel

theorem singleton_two_pins : canonical (false,true,false,false)=
    some [ModFour.pinRow ((0,1),false),ModFour.pinRow ((0,2),true)] := by decide +kernel

theorem pattern_read (p : Pattern) : patternOf (0,1,2) (assignment p)=p := by
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> rfl

theorem pin_survives (i j : Fin 3) (b : Bool)
    (h : ∀ p : Pattern,allows threeAllowed p=true→edgeBit (assignment p) (i.val,j.val)=b) :
    edgeBit (assignment (false,false)) (i.val,j.val)=b := by
  have all : ∀ (i j : Fin 3) (b : Bool),
    (∀ p : Pattern,allows threeAllowed p=true→edgeBit (assignment p) (i.val,j.val)=b)→
      edgeBit (assignment (false,false)) (i.val,j.val)=b := by decide +kernel
  exact all i j b h

/-- The relation with exactly three normalized patterns cannot be expressed
by any conjunction of parity pins on just these three variables. -/
theorem pins_insufficient (ps : List Pin) (scope : ∀ p∈ps,p.1.1≤2 ∧ p.1.2≤2) :
    ¬∀ a : Nat→Bool,(equations ps).Holds a↔allows threeAllowed (patternOf (0,1,2) a)=true := by
  intro exactEncoding
  have fit : (equations ps).Holds (assignment (false,false)) := by
    apply (pins_hold _ _).mpr
    intro p pm
    obtain ⟨li,lj⟩ := scope p pm
    let i : Fin 3 := ⟨p.1.1,by omega⟩
    let j : Fin 3 := ⟨p.1.2,by omega⟩
    apply pin_survives i j p.2
    intro pat allowed
    have yes : (equations ps).Holds (assignment pat) :=
      (exactEncoding (assignment pat)).mpr (by simpa [pattern_read] using allowed)
    exact (pins_hold _ _).mp yes p pm
  have impossible := (exactEncoding _).mp fit
  rw [pattern_read] at impossible
  contradiction

#print axioms one_ternary
#print axioms affine_line
#print axioms singleton_two_pins
#print axioms pins_insufficient

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleTable.Controls
