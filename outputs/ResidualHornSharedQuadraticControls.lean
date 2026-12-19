import ResidualHornSharedQuadraticNative
import ResidualHornSharedJoinControls

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open SharedJoinHardness (Frames Joint summarize)

set_option maxHeartbeats 4700000
set_option maxRecDepth 34000

private def fanoLines : Equations :=
  [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]].map fun vs => ⟨vs,true⟩

private def pairConflicts : CNF Nat :=
  (List.range 7).flatMap fun u => (List.range 7).filterMap fun v =>
    if u < v then some [(u,false),(v,false)] else none

private def exactOneFano : Frames := (pairConflicts,fanoLines)

theorem fano_quadratic_refutation :
    (XORSAT.solve exactOneFano.2 = true ∧ TwoSAT.solve exactOneFano.1 = true) ∧
    (lift exactOneFano).length = 77 ∧ refute exactOneFano = some false ∧ ¬ Joint exactOneFano := by
  have contradictionFound : refute exactOneFano = some false := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,contradictionFound,?_⟩
  exact fun yes => Bool.false_ne_true ((refute_exact contradictionFound).mpr yes)

private def hole : Frames :=
  ([[(3,false),(4,true)],[(0,true),(2,false)],[(2,true),(4,true)],[(2,true),(0,false)],[(0,false),(3,true)]],
   [⟨[0,2,4],false⟩])

private def holeMoments (v : Nat) : Bool :=
  [single 0,single 2,product 0 2,product 0 3,product 2 3].contains v

theorem feasible_but_inconsistent_products :
    (lift hole).Holds holeMoments ∧ ¬ Coupled (coordinateNames hole) holeMoments ∧
    refute hole = none ∧ ¬ Joint hole := by
  have explicit : ∀ e ∈ lift hole,e.Holds holeMoments := by
    have checked : (lift hole).all (fun e => decide (e.Holds holeMoments)) = true := by decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp checked e he)
  refine ⟨explicit,?_,by decide +kernel,?_⟩
  · intro h
    have impossible : holeMoments (product 0 3) = holeMoments (single 0) * holeMoments (single 3) :=
      h 0 (by decide) 3 (by decide)
    exact (by decide : ¬ (holeMoments (product 0 3) = holeMoments (single 0) * holeMoments (single 3))) impossible
  · rintro ⟨a,ha,hb⟩
    have row := hb ⟨[0,2,4],false⟩ (by simp [hole])
    cases h0 : a 0 <;> cases h2 : a 2 <;> cases h3 : a 3 <;> cases h4 : a 4 <;>
      simp [hole,AffineEquation.Holds,Bool.add_eq_xor,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h2,h3,h4] at ha row

private def unitClash : CNF Nat := [[(0,true),(0,true),(0,true)],[(0,false),(0,false),(0,false)]]
private def clashBlocks := SharedJoinHardness.encode unitClash

theorem shared_join_refutation_control : SharedAffine.run 1 clashBlocks = none ∧
    refute (summarize clashBlocks) = some false ∧ run clashBlocks = some false := by
  have width : ∀ r ∈ unitClash,r.length = 3 := by simp [unitClash]
  have unsat : ¬ unitClash.Satisfiable := by
    rintro ⟨a,model⟩
    cases h : a 0 <;> simp [unitClash,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at model
  have before : SharedAffine.run 1 clashBlocks = none :=
    SharedJoinHardness.existing_run_abstains_on_unsat_image width unsat
  have allowed : clashBlocks.all (SharedClosure.eligible 1) = true :=
    List.all_eq_true.mpr (SharedJoinHardness.encode_shape unitClash)
  have check : refute (summarize clashBlocks) = some false := by decide +kernel
  exact ⟨before,check,by simp [run,before,allowed,check]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic
