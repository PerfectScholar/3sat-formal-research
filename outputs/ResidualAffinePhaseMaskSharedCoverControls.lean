import ResidualAffinePhaseMaskSharedCoverSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

def frame : Equations := [⟨[1,2,4],false⟩]

def first : Row := [(3,true),(2,true)]
def second : Row := [(3,true),(1,true)]
def third (sign : Bool) : Row := [(3,true),(4,sign)]
def fourth : Row := [(3,false),(2,true)]
def fifth : Row := [(3,false),(2,false)]

def parts (sign : Bool) : CNF Nat := [first,second,third sign,fourth,fifth]

def moments (q : Query) : List Nat × List Nat :=
  let mass := fun g => score ((6,q.1),g)
  (q.2.map (fun c => mass [c]),
    (AffineClauseVolume.BoundedOverlap.pairs q.2).map (fun p => mass [p.1,p.2]))

theorem equal_single_and_pair_masses : moments (frame,parts true) = moments (frame,parts false) :=
  by decide +kernel

theorem triple_separates : score ((6,frame),[first,second,third true]) = 8 ∧
    score ((6,frame),[first,second,third false]) = 0 :=
  ⟨by decide +kernel,by decide +kernel⟩

def fullCheck (cap : Nat) (sign : Bool) : Bool :=
  let q : Query := (frame,[]::parts sign)
  accepts cap (buildCore (cap+1) q,([],parts sign))

theorem coverage_separates : fullCheck 4 true = false ∧ fullCheck 5 true = true ∧ fullCheck 5 false = false :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem repeated_and_reordered_keys_share :
    let cache := buildCore 6 (frame,parts true)
    lookup (cache,[first,second]) = lookup (cache,[second,first,first]) :=
  by decide +kernel

def gate : Row := [(5,true)]
def shifted : Row := [(3,false),(6,false)]
def gateFrame : Equations := frame ++ [⟨[2,5,6],false⟩]
def gated (sign : Bool) : Query := (gateFrame,[gate,first,second,third sign,fourth,shifted])

theorem four_leaves_gate : gate ∈ (FourDenial.contract (gated true)).2 := by decide +kernel

theorem cached_sweep_removes_gate :
    contract 5 (gated true) = (gateFrame,[first,second,third true,fourth,shifted]) := by decide +kernel

theorem flipped_gate_has_no_witness :
    accepts 5 (buildCore 6 (gated false),(gate,(gated false).2.drop 1)) = false := by decide +kernel

theorem gated_has_model : AffineClauseVolume.Satisfiable (gated true) := by
  let a : Assignment := fun i => [2,3,4,5].contains i
  have board : gateFrame.Holds a := by
    intro r used
    have kind : r = ⟨[1,2,4],false⟩ ∨ r = ⟨[2,5,6],false⟩ := by simpa [gateFrame,frame] using used
    rcases kind with rfl | rfl <;> decide +kernel
  exact ⟨a,board,by decide +kernel⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass.Controls
