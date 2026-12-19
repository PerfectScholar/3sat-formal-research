import ResidualNAEQuadraticFixedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Fixed.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

def source (sign : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,sign)]]

private theorem shape (sign : Bool) : (source sign).IsExactThreeDistinct := by
  apply (EUThreeSAT.syntaxCheck_iff _).mp
  cases sign <;> rfl

private theorem satNAE : (source true).NAESatisfiable :=
  ⟨fun v => v == 0,rfl⟩

private theorem unsatNAE : ¬ (source false).NAESatisfiable := by
  rintro ⟨a,ha⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
    simp [source,CNF.evalNAE,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1,h2] at ha

theorem opposite_answers_at_fixed_points :
    Iteration.Feasible (image (source true)) ∧ ¬ Iteration.Feasible (image (source false)) ∧
      run (image (source true)) = none ∧ run (image (source false)) = none := by
  refine ⟨(image_exact _).mpr ⟨shape true,satNAE⟩,?_,image_undecided _,image_undecided _⟩
  exact fun h => unsatNAE ((image_exact _).mp h).2

private def observation (sign : Bool) :=
  let e := image (source sign)
  (Iteration.fuel e,e.1 - Budget.floor e.2,Budget.pins e,(Iteration.advance e).isSome,run e)

#eval (observation true,observation false)

#print axioms opposite_answers_at_fixed_points

end CanonicalResidual.NAE.QuadraticStar.Batch.Fixed.Controls
