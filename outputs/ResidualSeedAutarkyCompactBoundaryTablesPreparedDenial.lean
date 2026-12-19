import ResidualSeedAutarkyCompactBoundaryTablesQuartetParitySolve
import ResidualAffinePreparedDenialTerminal

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.PreparedDenial

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
attribute [local irreducible] AffinePreparedDenialTerminal.solve ParityChain.decideLive

def attempt (tape : CoverEliminate.AffineFrame.Tape) (s : AffineAbsorption.State) : Option Bool :=
  (AffinePreparedDenialTerminal.solve tape.1 s.2).orElse (fun _ => ParityChain.decideLive s)

theorem attempt_sound : QuartetParity.SoundExit attempt := by
  intro es f b live hit
  change (AffinePreparedDenialTerminal.solve (AffineSharedElimination.Update.prepare es) f).orElse
    (fun _ => ParityChain.decideLive (es,f)) = some b at hit
  cases direct : AffinePreparedDenialTerminal.solve (AffineSharedElimination.Update.prepare es) f with
  | none =>
    exact ParityChain.decideLive_exact live (by simpa only [direct,Option.orElse_none] using hit)
  | some answer =>
    obtain rfl := Option.some.inj (by simpa only [direct,Option.orElse_some] using hit)
    exact AffinePreparedDenialTerminal.solve_exact live direct

def solve (s : AffineAbsorption.State) : Option Bool := QuartetParity.solveUsing attempt s

def sat (f : CNF Nat) : Option Bool := solve ([],f)

theorem solve_exact {s : AffineAbsorption.State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Satisfiable s := QuartetParity.solveUsing_exact attempt_sound hit

theorem sat_exact {f : CNF Nat} {b : Bool} (hit : sat f = some b) : b = true ↔ f.Satisfiable := by
  refine (solve_exact hit).trans ?_
  exact ⟨fun ⟨a,_,model⟩ => ⟨a,model⟩,fun ⟨a,model⟩ =>
    ⟨a,fun _ h => (List.not_mem_nil h).elim,model⟩⟩

#print axioms attempt_sound
#print axioms solve_exact
#print axioms sat_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.PreparedDenial
