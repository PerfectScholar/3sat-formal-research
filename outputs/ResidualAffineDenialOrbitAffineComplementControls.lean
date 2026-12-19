import ResidualAffineDenialOrbitCollectiveCoverControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineCoverLeaf (Query)
open CollectiveCover.Controls (cell point triangle)

set_option maxRecDepth 21000
set_option maxHeartbeats 5500000

def lift : Table :=
  ([⟨[0],false⟩,⟨[5],false⟩,⟨[3],false⟩],
    [[false,false,false],[false,true,false],[true,false,true]])

def banks (sign : Bool) : List Table :=
  [lift,cell [[1],[4]] [false,false],cell [[0,1],[3]] [sign,false]]

def residual (sign : Bool) : Query :=
  ([],TwoKernels.pinned point.1.2 point.2 :: (banks sign).flatMap PeriodQuotient.render)

def raw (sign : Bool) : CNF Nat :=
  [[(3,true),(4,true)],[(0,true),(5,true),(3,true)],[(0,true),(5,false),(3,true)],
    [(0,false),(5,true),(3,false)],[(1,true),(4,true)],
    [(0,true),(1,!sign),(3,true)],[(0,false),(1,sign),(3,true)]]

theorem missing_word_control :
    let missing := [true,false,true,false]
    let t : Table := ((List.range 4).map (fun i => ⟨[i],false⟩),
      (Cslib.BitString.enumList 4).filter (· != missing))
    recover t = missing ∧ complement t = some (TwoKernels.pinned t.1 missing) := by
  decide +kernel

theorem rebased_period :
    let rebase := table (localQuery (point,lift))
    let compressed := prepare (point,lift)
    (lift.1.length,lift.2.length,rebase.1.length,rebase.2.length,
      compressed.1.length,compressed.2.length) = (3,3,2,2,1,1) ∧
      (learn (point,lift)).isSome = true := by decide +kernel

theorem opposite_conditional_answers :
    CollectiveCover.bill (point,banks false) = CollectiveCover.bill (point,banks true) ∧
    CollectiveCover.certified (point,banks false) = false ∧
    CollectiveCover.certified (point,banks true) = false ∧
    run (point,banks false) = some false ∧ run (point,banks true) = some true := by
  decide +kernel

def noise : Table := cell [[6],[7]] [false,false]

theorem mixed_sound_control :
    learn (point,noise) = none ∧ run (point,noise :: banks false) = some false ∧
    run (point,noise :: banks true) = none := by decide +kernel

theorem integrated_deletion :
    (PeriodQuotient.Reclassify.closeUsing (CollectiveCover.shrinkUsing false) (residual false)).2.length = 6 ∧
    (PeriodQuotient.Reclassify.closeUsing (CollectiveCover.shrinkUsing true) (residual false)).2.length = 5 ∧
    (PeriodQuotient.Reclassify.closeUsing (CollectiveCover.shrinkUsing true) (residual true)).2.length = 6 := by decide +kernel

#print axioms missing_word_control
#print axioms rebased_period
#print axioms opposite_conditional_answers
#print axioms mixed_sound_control
#print axioms integrated_deletion
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Controls
