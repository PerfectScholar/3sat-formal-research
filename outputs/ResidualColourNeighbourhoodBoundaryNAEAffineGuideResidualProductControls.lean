import ResidualColourNeighbourhoodBoundaryNAEAffineGuideResidualProductNative
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideResidualProductLower

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open PhaseJoin.AffineClauseLearning (pin)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected_preserves)

set_option maxRecDepth 25700
set_option maxHeartbeats 33000000

private def leftRow : Row := [(2,true),(3,true),(4,true)]
private def rightRow : Row := [(6,true),(7,true),(8,true)]
private def core : Formula := [leftRow,rightRow]

private def raw : Formula :=
  [leftRow,[(2,true),(5,true)],[(2,true),(5,true),(0,false)],[(2,true),(5,true),(1,true)],
   rightRow,[(6,true),(9,true)],[(6,true),(9,true),(0,false)],[(6,true),(9,true),(1,true)]]

private def closed : Board := Propagation.close (Propagation.init raw)

private theorem closed_raw : closed.2 = core := by decide +kernel

private theorem closed_count : (groups closed.2).length = 2 := by rw [closed_raw]; decide +kernel

private theorem closed_independent : independent closed = true := by decide +kernel

private theorem closed_bad (h : List Nat) (used : h ∈ groups closed.2) :
    HasLocalCountermodel closed h := by
  let counter (x : Nat) := ([1,5,9] : List Nat).contains x
  have model : closed.1.Holds counter := by
    change ∀ e ∈ closed.1, e.Holds counter
    decide +kernel
  refine ⟨counter,projected_preserves model h,?_⟩
  have each : ∀ h ∈ groups core, (TwoTerminal.localRows core h).evalNAE counter = false := by decide +kernel
  have no := each h (by simpa only [closed_raw] using used)
  rw [closed_raw,no]
  decide

private theorem closed_local (h : List Nat) (used : h ∈ groups closed.2) :
    RankSearch.Guides 1 (localBoard closed h) := by
  have all : (groups closed.2).all (fun h => RankSearch.check 1 (localBoard closed h)) = true := by decide +kernel
  exact RankSearch.check_sound 1 _ (List.all_eq_true.mp all h used)

theorem bridged_control :
    (groups raw).length = 1 ∧ (groups closed.2).length = 2 ∧
      Propagation.recognize 1 raw = false ∧ preprocess 1 raw = true ∧ solve 1 raw = some true := by
  have chart : ∀ r ∈ closed.2,r.length ≤ 3 := by rw [closed_raw]; decide +kernel
  have legal : ∀ r ∈ closed.2,r ≠ [] := by rw [closed_raw]; decide +kernel
  have limit : 1 < (groups closed.2).length := by rw [closed_count]; decide
  obtain ⟨found,old⟩ := factor_search_gap chart legal closed_independent closed_bad closed_local limit
  exact ⟨by decide +kernel,closed_count,old,found,by simp [solve,show preprocess 1 raw = true from found]⟩

private def thin : RankSearch.System :=
  [⟨[2,3],false⟩,pin (4,false),⟨[6,7],false⟩,pin (8,false),⟨[2,6],true⟩]

private def coupled : Board := (thin ++ chart core,core)

theorem coupled_control :
    (groups coupled.2).length = 2 ∧
      (groups coupled.2).all (fun h => RankSearch.check 1 (localBoard coupled h)) = true ∧
      independent coupled = false ∧ certified 1 coupled = false ∧ ¬ BoardSat coupled := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have impossible : XORSAT.solve (Propagation.close coupled).1 = false := by decide +kernel
  rintro ⟨a,model⟩
  have kept := (Propagation.close_exact coupled a).mpr model
  have contradiction' := (XORSAT.solve_eq_true_iff _).mpr ⟨a,kept.1⟩
  rw [impossible] at contradiction'
  contradiction

private def crossing : RankSearch.Eqn := ⟨[2,3,4,6,7,8],false⟩
private def redundant : Board := (crossing :: chart core,core)

theorem redundant_crossing_control :
    (∀ h ∈ groups redundant.2, ∃ v ∈ crossing.vars, v ∉ h) ∧
      independent redundant = true ∧ certified 1 redundant = true := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

#eval ((groups raw).length,(groups closed.2).length,Propagation.recognize 1 raw,preprocess 1 raw,
  independent coupled,certified 1 coupled,independent redundant,certified 1 redundant)

#print axioms bridged_control
#print axioms coupled_control
#print axioms redundant_crossing_control

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct
