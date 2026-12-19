import ResidualColourApexFoldRaw
import ResidualAffineDemandGroundingBarrier

namespace CanonicalResidual.ColourApexFold.Controls

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.AffineHallDemands.DemandGrounding

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

def recovered : Graph := image Barrier.source

theorem barrier_graph_recognized : readGraph Barrier.source = some recovered := by apply beq_iff_eq.mp; decide +kernel

theorem barrier_apex_recognized : 10 ∈ recovered.1 ∧ eligible recovered 10 = true := by
  constructor <;> decide +kernel

theorem barrier_reduces_to_five_vertices : (reduced recovered 10).1 = [0,1,2,3,4] := by
  apply beq_iff_eq.mp
  decide +kernel

theorem previous_barrier_raw_rejected (rank cap held width : Nat) : solveCNF rank cap held width Barrier.raw = some false := by
  obtain ⟨b,done⟩ := solve_graph_decides barrier_apex_recognized.1 barrier_apex_recognized.2
  have mixed : attempt Barrier.source = some b := by simp [attempt,barrier_graph_recognized,done]
  have no : b = false := Bool.eq_false_iff.mpr (fun h => Barrier.mixed_unsatisfiable ((attempt_exact mixed).mp h))
  simp [solveCNF,Barrier.raw_decodes,mixed,no]

def shared : Graph := (List.range 6,[(0,1),(1,2),(0,3),(1,3),(0,4),(2,4),(3,5),(4,5)])

def graphRaw (g : Graph) : CNF Nat :=
  AffineScopedImage.reify (g.1.map fun v => (name v 0,name v 1,name v 2,true)) (encoding g).2

theorem shared_cover_is_nonbijective : eligible shared 5 = true ∧
    (base shared 5).length = 3 ∧ (shadows shared 5).length = 2 ∧
    (shadows shared 5).all (fun t => (base shared 5).any (containsLinks shared (base shared 5) t)) = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem shared_raw_accepted (rank cap held width : Nat) : solveCNF rank cap held width (graphRaw shared) = some true := by
  have decoded : Raw.decode (graphRaw shared) = encoding shared := by apply beq_iff_eq.mp; decide +kernel
  have read : readGraph (encoding shared) = some shared := by apply beq_iff_eq.mp; decide +kernel
  have solved : solveGraph shared = some true := by apply beq_iff_eq.mp; decide +kernel
  simp [solveCNF,decoded,attempt,read,solved]

def uncovered : Graph := (List.range 6,[(0,1),(0,2),(1,2),(3,5),(4,5)])
def uncoveredModel (x : Nat) : Bool := ([0,4,8,9,13,17] : List Nat).contains x

theorem uncovered_still_satisfiable : Satisfiable (encoding uncovered) :=
  ⟨uncoveredModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

theorem uncovered_false_reduction : (shadows uncovered 5).all (fun x =>
    (shadows uncovered 5).all (fun y => !adjacent uncovered x y)) = true ∧
    TwoSAT.solve (twoCNF (reduced uncovered 5)) = false ∧ eligible uncovered 5 = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def chorded : Mixed := (Barrier.source.1,Barrier.source.2 ++ across (0,2))
def chordedRaw : CNF Nat := AffineScopedImage.reify Barrier.gates chorded.2

theorem chorded_mixed_unsatisfiable : ¬ Satisfiable chorded := by
  rintro ⟨a,board,ordinary⟩
  have both : (Barrier.source.2 ++ across (0,2)).eval a = true := ordinary
  rw [CNF.eval_append] at both
  exact Barrier.mixed_unsatisfiable ⟨a,board,(Bool.and_eq_true_iff.mp both).1⟩

theorem chorded_raw_decodes : Raw.decode chordedRaw = chorded := by apply beq_iff_eq.mp; decide +kernel

theorem chorded_raw_unsatisfiable : ¬ chordedRaw.Satisfiable := by
  intro sat
  exact chorded_mixed_unsatisfiable (chorded_raw_decodes ▸ (Raw.decode_sat chordedRaw).mpr sat)

theorem chorded_fold_unresolved : attempt (Raw.decode chordedRaw) = none := by
  have recognised : readGraph chorded = some (image chorded) := by apply beq_iff_eq.mp; decide +kernel
  have noApex : solveGraph (image chorded) = none := by apply beq_iff_eq.mp; decide +kernel
  simp [chorded_raw_decodes,attempt,recognised,noApex]

end CanonicalResidual.ColourApexFold.Controls
