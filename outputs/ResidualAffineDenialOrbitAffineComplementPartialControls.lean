import ResidualAffineDenialOrbitAffineComplementFeedbackControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (enumList)
open Cofactor (Assignment)
open CollectiveCover.Controls (point)

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

def allowed (even : Bool) : List Word :=
  if even then [[false,false,false],[false,true,true],[true,false,false]]
  else [[false,false,true],[false,true,false],[true,false,true]]

def denied (even : Bool) : List Word := (enumList 3).filter fun w => !(allowed even).contains w

def bank (u v w : Nat) (even : Bool) : Table :=
  ([⟨[u],false⟩,⟨[v],false⟩,⟨[w],false⟩],denied even)

def family (conflict : Bool) : List Table :=
  [bank 5 0 1 true,bank 6 1 2 true,bank 7 0 2 (!conflict)]

def target : Table := (point.1.2,[point.2])

def clauses (u v w : Nat) (even : Bool) : CNF Nat :=
  (denied even).map fun code => List.zipWith (fun i b => (i,!b)) [u,v,w] code

def raw (conflict : Bool) : CNF Nat :=
  [[(3,true),(4,true)]] ++ clauses 5 0 1 true ++ clauses 6 1 2 true ++ clauses 7 0 2 (!conflict)

theorem noncoordinate_consequence :
    let t := bank 5 0 1 true
    t.2.length = 5 ∧ AffineComplement.learn (point,t) = none ∧
      constraints t = [⟨[0,1],false⟩] := by decide +kernel

theorem earlier_undecided :
    AffineComplement.Feedback.run (point,family true) = none ∧
      AffineComplement.Feedback.run (point,family false) = none ∧
      CollectiveCover.certified (point,family true) = false ∧
      CollectiveCover.certified (point,family false) = false := by decide +kernel

theorem opposing_partial_answers :
    run (point,family true) = some false ∧ run (point,family false) = none ∧
      (close (point,family false)).2.1.length = 4 ∧ (close (point,family false)).2.2.length = 3 := by
  decide +kernel

theorem comparison_survives : Survives (point,family false) := by
  let a : Assignment := fun _ => false
  refine ⟨a,?_,?_⟩
  · simp [point,CollectiveCover.conditioned,TwoKernels.leftRegion,TwoKernels.pinned,
      AffineSystem.Holds,AffineEquation.Holds,AffineDenialOrbit.rowWith,a]
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | tail
    · decide +kernel
    rcases List.mem_cons.mp tail with rfl | last
    · decide +kernel
    obtain rfl := List.mem_singleton.mp last
    decide +kernel

theorem route_gain :
    let p : CollectiveCover.Work := ([],target :: family true)
    CollectiveCover.testWith CollectiveCover.feedbackCheck p target point.2 = false ∧
      CollectiveCover.test p target point.2 = true := by decide +kernel

#print axioms noncoordinate_consequence
#print axioms earlier_undecided
#print axioms opposing_partial_answers
#print axioms comparison_survives
#print axioms route_gain
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial.Controls
