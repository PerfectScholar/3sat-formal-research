import ResidualAffinePhaseMaskDenialAntichainSolve
import ResidualAffinePhaseMaskCrossingControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open Cofactor (Assignment)
open Crossing.Controls (sample graph relation)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

def tied (b : Bool) : Query := ([relation],sample b)

theorem unlinked_kept : contract ([],sample true) = ([],sample true) := by decide +kernel

theorem linked_merges : contract (tied true) = ([relation],graph 2 3 4 true) := by decide +kernel

theorem flipped_keeps_five : (contract (tied false)).2.length = 5 := by decide +kernel

def narrow : Row := [(1,true),(3,true),(4,true)]
def wide : Row := [(2,true),(3,true)]

theorem strict_containment : contract ([relation],[narrow,wide]) = ([relation],[wide]) ∧
    contract ([relation],[wide,narrow]) = ([relation],[wide]) :=
  ⟨by decide +kernel,by decide +kernel⟩

def tiedTriple : Query :=
  ([relation,⟨[2,5],false⟩],graph 1 3 4 true ++ graph 2 3 4 true ++ graph 5 3 4 true)

theorem triple_restores_counting :
    AffineClauseVolume.BoundedOverlap.solve tiedTriple = none ∧
    contract tiedTriple = (tiedTriple.1,graph 5 3 4 true) ∧
    AffineClauseVolume.BoundedOverlap.solve (contract tiedTriple) = some true := by
  have merge : contract tiedTriple = (tiedTriple.1,graph 5 3 4 true) := by decide +kernel
  have before : AffineClauseVolume.BoundedOverlap.solve tiedTriple = none := by decide +kernel
  have after : AffineClauseVolume.BoundedOverlap.solve (tiedTriple.1,graph 5 3 4 true) = some true := by decide +kernel
  exact ⟨before,merge,merge.symm ▸ after⟩

theorem triple_decided : solve tiedTriple = some true := by
  have merge : contract tiedTriple = (tiedTriple.1,graph 5 3 4 true) := triple_restores_counting.2.1
  let small : Query := (tiedTriple.1,graph 5 3 4 true)
  have reduces : contract tiedTriple = small := merge
  have compact : prepare small = small := by decide +kernel
  have twice : prepare tiedTriple = prepare small := by
    have reduced : contract small = small := by
      rw [← reduces]
      exact contract_idempotent _
    simp [prepare,reduces,reduced]
  have count : AffineClauseVolume.BoundedOverlap.solve small = some true := by
    rw [← reduces]
    exact triple_restores_counting.2.2
  simp [solve,twice,compact,attempt,count]

def implied : Row := [(1,true),(2,true)]
def leftCover : Row := [(1,true),(3,true)]
def rightCover : Row := [(2,true),(3,false)]
def collective : Query := ([],[implied,leftCover,rightCover])

theorem collective_is_fixed : contract collective = collective := by decide +kernel

theorem collective_has_redundant_clause (a : Assignment) :
    collective.2.eval a = CNF.eval a [leftCover,rightCover] := by
  cases x : a 1 <;> cases y : a 2 <;> cases z : a 3 <;>
    simp [collective,implied,leftCover,rightCover,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain.Controls
