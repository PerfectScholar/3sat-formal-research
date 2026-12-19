import ResidualAffineCoverLeafSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverLeaf

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
private abbrev encFamily := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

set_option maxRecDepth 15500
set_option maxHeartbeats 9200000

def full : Query := ([],[[⟨[0],false⟩],[⟨[1],false⟩],[⟨[0,1],false⟩]])

def half : Query := ([],full.2.map fun d => ⟨[2],false⟩ :: d)

def shiftedParity : Query := ([],[[⟨[0],false⟩],[⟨[1],false⟩],[⟨[0,1],true⟩]])

def pairwiseNoncontained (q : Query) : Bool :=
  q.2.all fun e => (strip q.2 e).all fun d =>
    !AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.implies (e ++ q.1,d)

theorem full_and_half_are_counted_exactly :
    pairwiseNoncontained full = true ∧ pairwiseNoncontained half = true ∧
      (sweep full).1.2 = [] ∧ (sweep half).1.2 = [] ∧
      run full = some false ∧ run half = some true := by
  decide +kernel

private theorem allOff (ds : Denials) :
    (ds.all fun d => d.all fun e => decide (e.Holds (fun _ => false))) = true ↔
      ∀ d ∈ ds,d.Holds (fun _ => false) := by
  simp only [List.all_eq_true,decide_eq_true_eq,AffineSystem.Holds]

theorem full_and_half_have_three_way_overlap :
    (∀ d ∈ full.2,d.Holds (fun _ => false)) ∧ ∀ d ∈ half.2,d.Holds (fun _ => false) := by
  exact ⟨(allOff _).mp (by decide +kernel),(allOff _).mp (by decide +kernel)⟩

theorem same_parity_support_can_stall :
    (full.2.map (List.map AffineEquation.vars) = shiftedParity.2.map (List.map AffineEquation.vars)) ∧
      leaf shiftedParity = none ∧ run shiftedParity = none ∧ SAT shiftedParity := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  refine ⟨fun _ => true,?_⟩
  simp [shiftedParity,AffineSystem.Holds,AffineEquation.Holds]
  decide

def overlapCNF : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(2,true),(3,true)]]

def splitCNF : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(1,true),(4,true)]]

theorem three_way_path_families_split :
    pairwiseNoncontained ([],encFamily overlapCNF) = true ∧ pairwiseNoncontained ([],encFamily splitCNF) = true ∧
      runCNF overlapCNF = some true ∧ leaf ([],encFamily splitCNF) = none ∧ runCNF splitCNF = none := by
  decide +kernel

theorem path_families_both_have_three_way_overlap :
    (∀ d ∈ encFamily overlapCNF,d.Holds (fun _ => false)) ∧
      ∀ d ∈ encFamily splitCNF,d.Holds (fun _ => false) := by
  exact ⟨(allOff _).mp (by decide +kernel),(allOff _).mp (by decide +kernel)⟩

end CanonicalResidual.PhaseJoin.AffineCoverLeaf

