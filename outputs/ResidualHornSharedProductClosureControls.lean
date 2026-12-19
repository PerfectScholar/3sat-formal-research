import ResidualHornSharedProductClosureNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Frames Joint)

set_option maxHeartbeats 3800000
set_option maxRecDepth 30000

private def oldHole : Frames :=
  ([[(3,false),(4,true)],[(0,true),(2,false)],[(2,true),(4,true)],[(2,true),(0,false)],[(0,false),(3,true)]],
   [⟨[0,2,4],false⟩])

theorem earlier_hole_refuted : SharedQuadratic.refute oldHole = none ∧ solve oldHole = some false := by
  decide +kernel

private def cascade : Frames :=
  ([[(4,false),(2,false)],[(0,false),(1,false)],[(4,true),(1,true)],[(2,true),(1,true)],[(0,true),(3,true)]],
   [⟨[0,1,3],true⟩])

theorem second_round_needed :
    let q := prepare cascade
    XORSAT.solve (install q (pass q q.2.2)) = true ∧
    XORSAT.solve (install q (pass q (pass q q.2.2))) = false ∧ solve cascade = some false := by
  decide +kernel

private def constantAndFree : Frames := ([[(0,true)],[(1,false),(1,true)]],[])

theorem product_feedback_certifies_sat :
    tight (lift constantAndFree) (prepare constantAndFree).2.1 = false ∧ solve constantAndFree = some true := by
  decide +kernel

private def closedHole : Frames :=
  ([[(4,true),(0,true)],[(4,true),(3,false)],[(1,false),(4,false)],[(1,true),(3,false)],
    [(2,false),(3,true)],[(1,true),(2,true)]], [⟨[0,2,4],false⟩])

private theorem closedHole_unsat : ¬ Joint closedHole := by
  rintro ⟨a,ordinary,affine⟩
  have constraint := affine ⟨[0,2,4],false⟩ (by simp [closedHole])
  cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;> cases h4 : a 4 <;>
    simp [closedHole,AffineEquation.Holds,Bool.add_eq_xor,CNF.eval_cons,Clause.eval_cons,Literal.eval,
      h0,h1,h2,h3,h4] at ordinary constraint

theorem closed_relaxation_still_insufficient :
    XORSAT.solve (close closedHole) = true ∧ ¬ Joint closedHole ∧ solve closedHole = none := by
  have live : XORSAT.solve (close closedHole) = true := by decide +kernel
  refine ⟨live,closedHole_unsat,?_⟩
  have allowed : closedHole.1.all binaryCheck = true := by decide
  have no : solve closedHole ≠ some true := fun got => closedHole_unsat ((solve_exact got).mp rfl)
  by_cases answer : tight (close closedHole) (prepare closedHole).2.1 = true
  · exact (no (by simp [solve,decideAt,allowed,show install (prepare closedHole) (finish (prepare closedHole)).1 =
      close closedHole from rfl,live,answer])).elim
  · simp [solve,decideAt,allowed,show install (prepare closedHole) (finish (prepare closedHole)).1 =
      close closedHole from rfl,live,answer]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductClosure
