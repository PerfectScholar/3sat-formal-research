import ResidualAffinePhaseMaskSeedBinary

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)

def core (conflict : Bool) : CNF Nat :=
  [[(1,true),(2,true)],[(1,true),(3,true)],[(2,true),(3,true)],[(2,false),(3,true)],
   [(1,false),(2,true)],[(1,conflict),(2,false)]]

def family (conflict : Bool) : Query := ([⟨[1,2,3],false⟩],core conflict)

def original (conflict : Bool) : Query :=
  ([⟨[1,2,3],true⟩],(core conflict).map (List.map fun l => (l.1,!l.2)))

def probe (conflict : Bool) : Probe := (Hardness.lift (original conflict),(0,true))

theorem same_support : (core true).map (List.map Prod.fst) = (core false).map (List.map Prod.fst) := rfl

theorem source_live (conflict : Bool) : Satisfiable (probe conflict).1 := by
  refine ⟨fun _ => true,?_,Hardness.high_model (original conflict).2⟩
  intro e he
  have eq : e = ⟨[1,2,3],true⟩ := List.mem_singleton.mp he
  subst e
  rfl

set_option maxRecDepth 13000
set_option maxHeartbeats 10000000

theorem pure_binary_live :
    TwoSAT.solve (core true) = true ∧ TwoSAT.solve (core false) = true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem old_declines_both (b : Bool) : Separator.solve 2 (family b) = none := by
  cases b <;> decide +kernel

theorem old_probe_declines (b : Bool) : Separator.tryMask (probe b) = none := by
  cases b <;> decide +kernel

theorem new_decides_both :
    solve (family true) = some false ∧ solve (family false) = some true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem actual_probe_decisions :
    tryMask (probe true) = some false ∧ tryMask (probe false) = some true := by
  refine ⟨?_,?_⟩ <;> decide +kernel

theorem actual_probe_pin :
    prune (probe false) = pinState (probe false).1 0 false := by decide +kernel

theorem wide_inconsistent_denial_erased :
    encode ([⟨[1,2,3],false⟩,⟨[1,2,3],true⟩] : Equations) = some [] := by decide +kernel

theorem live_three_name_denial_declined :
    encode ([⟨[1,2],false⟩,⟨[2,3],false⟩] : Equations) = none := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary.Controls
