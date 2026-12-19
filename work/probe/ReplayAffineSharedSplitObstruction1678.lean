import ResidualAffineSharedSplitObstructionNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit.Replay

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open BoundaryStates (MajorityClosed)
open CanonicalResidual.AffineSharedElimination (Batch)

def five : Equations := [⟨[0,1,2,3,4],false⟩]

def coordinate : Eqn := ⟨[0],false⟩

def pair : Eqn := ⟨[1,2],false⟩

def triple : Eqn := ⟨[1,2,3],false⟩

def exterior : Eqn := ⟨[2,77],false⟩

def probes : Batch := (five,[coordinate,pair,triple,exterior])

theorem five_live : XORSAT.Satisfiable five :=
  ⟨fun _ => false,by
    intro e he
    simp [five] at he
    subst e
    rfl⟩

theorem five_coordinate_support : freeSupport probes coordinate = [1,2,3,4] := rfl

theorem five_blocks_every_listed_probe (e : Eqn) (he : e ∈ probes.2) :
    ¬ ∀ b, MajorityClosed (Fiber five e b) :=
  wide_coordinate_blocks_single_split (v := 0) he (by simp [probes,coordinate]) five_live
    (by change 3 < (freeSupport probes coordinate).length; rw [five_coordinate_support]; decide)

def aliased : Equations := [⟨[0,1,2,3],false⟩,⟨[4,5],true⟩]

def wideTest : Eqn := ⟨[0,3,4,5],false⟩

def shortTest : Eqn := ⟨[1,2],false⟩

def positive : Batch := (aliased,[wideTest,shortTest])

theorem aliased_table : profiles positive = [[1,2],[1,2]] := rfl

theorem aliased_wide_test_shift : phaseShift positive wideTest = true := rfl

theorem aliased_wide_test_passes : check (aliased,wideTest) = true := rfl

theorem aliased_pair_passes : check (aliased,shortTest) = true := rfl

#eval profiles probes
#eval profiles positive
#eval ([coordinate,pair,triple,exterior].map fun e => (branchCheck five e false,branchCheck five e true))
#eval (branchCheck aliased wideTest false, branchCheck aliased wideTest true)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit.Replay
