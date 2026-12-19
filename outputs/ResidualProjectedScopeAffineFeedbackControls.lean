import ResidualProjectedScopeAffineFeedbackNative

namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback.Controls

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open Join (Board)

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

def parityRows (x y z : Nat) (bit : Bool) : CNF Nat :=
  [[(x,true),(y,true),(z,bit)],[(x,true),(y,false),(z,!bit)],
   [(x,false),(y,true),(z,!bit)],[(x,false),(y,false),(z,bit)]]

theorem parityRows_exact (a : Nat → Bool) (x y z : Nat) (b : Bool) :
    (parityRows x y z b).eval a = true ↔ ((a x ^^ a y) ^^ a z) = b := by
  cases b <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [parityRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz]

/-- Four supports with pairwise single-variable intersections. -/
def tetrahedron (bit : Bool) : CNF Nat :=
  parityRows 0 1 2 false ++ parityRows 0 3 4 false ++
    parityRows 1 3 5 false ++ parityRows 2 4 5 bit

theorem tetrahedron_exact (b : Bool) : (tetrahedron b).Satisfiable ↔ b = false := by
  constructor
  · rintro ⟨a,model⟩
    simp only [tetrahedron,CNF.eval_append,Bool.and_eq_true,parityRows_exact] at model
    obtain ⟨⟨⟨one,two⟩,three⟩,four⟩ := model
    have grouped :
        ((((a 0 ^^ a 1) ^^ a 2) ^^ ((a 0 ^^ a 3) ^^ a 4)) ^^
          (((a 1 ^^ a 3) ^^ a 5) ^^ ((a 2 ^^ a 4) ^^ a 5))) =
        ((((a 0 ^^ a 0) ^^ (a 1 ^^ a 1)) ^^ ((a 2 ^^ a 2) ^^ (a 3 ^^ a 3))) ^^
          ((a 4 ^^ a 4) ^^ (a 5 ^^ a 5))) := by
      simp only [← Bool.add_eq_xor]
      abel
    simpa [one,two,three,four] using grouped
  · rintro rfl
    refine ⟨fun _ => false,?_⟩
    simp [tetrahedron,CNF.eval_append,parityRows_exact]

private def parityReadout :=
  (ScopePeel.raw (tetrahedron false),ScopePeel.raw (tetrahedron true),
   raw (tetrahedron false),raw (tetrahedron true))

#guard parityReadout == (none,none,some true,some false)
#eval parityReadout

private def cascade : Board :=
  [Join.rowFactor [(0,true),(1,true),(2,true)],
   Join.rowFactor [(0,false),(3,true),(4,true)],
   ([0,1],[[],[0,1]]),([0,2],[[],[0,2]]),([3,4],[[],[3,4]])]

private def trace :=
  let first := round cascade
  let second := round first
  let third := round second
  (cascade.map (fun t => t.2.length),first.map (fun t => t.2.length),
   second.map (fun t => t.2.length),third.map (fun t => t.2.length),
   run cascade == third,round third == third,
   finish cascade,finish first,finish second)

#guard trace == ([7,7,2,2,2],[1,3,2,2,2],[1,1,1,1,2],[1,1,1,1,1],true,true,none,none,some true)
#eval trace

#print axioms parityRows_exact
#print axioms tetrahedron_exact

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback.Controls
