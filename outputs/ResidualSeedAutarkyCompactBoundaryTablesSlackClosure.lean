import ResidualAffineCoverSlackClosureAgenda
import ResidualSeedAutarkyCompactBoundaryTablesQuartetParityNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.SlackClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineSharedElimination.Update (encBook encStage)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev Out := encOption encBool

set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
attribute [local irreducible] AffinePrivateDenialPair.SlackClosureExit.solve ParityChain.decideLive

def attempt (tape : CoverEliminate.AffineFrame.Tape) (s : AffineAbsorption.State) : Option Bool :=
  (AffinePrivateDenialPair.SlackClosureExit.solve tape.1 s.2).orElse (fun _ => ParityChain.decideLive s)

theorem attempt_sound : QuartetParity.SoundExit attempt := by
  intro es f b live hit
  change (AffinePrivateDenialPair.SlackClosureExit.solve (AffineSharedElimination.Update.prepare es) f).orElse
    (fun _ => ParityChain.decideLive (es,f)) = some b at hit
  cases direct : AffinePrivateDenialPair.SlackClosureExit.solve (AffineSharedElimination.Update.prepare es) f with
  | none =>
    exact ParityChain.decideLive_exact live (by simpa only [direct,Option.orElse_none] using hit)
  | some answer =>
    obtain rfl := Option.some.inj (by simpa only [direct,Option.orElse_some] using hit)
    exact AffinePrivateDenialPair.SlackClosureExit.solve_exact live direct

def solve (s : AffineAbsorption.State) : Option Bool := QuartetParity.solveUsing attempt s

def sat (f : CNF Nat) : Option Bool := solve ([],f)

theorem solve_exact {s : AffineAbsorption.State} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Satisfiable s := QuartetParity.solveUsing_exact attempt_sound hit

theorem sat_exact {f : CNF Nat} {b : Bool} (hit : sat f = some b) : b = true ↔ f.Satisfiable := by
  refine (solve_exact hit).trans ?_
  exact ⟨fun ⟨a,_,model⟩ => ⟨a,model⟩,fun ⟨a,model⟩ =>
    ⟨a,fun _ h => (List.not_mem_nil h).elim,model⟩⟩

theorem attempt_poly : ComputableInPolyTime (fun p : CoverEliminate.AffineFrame.Tape × AffineAbsorption.State =>
    attempt p.1 p.2) (encPair encStage S) Out := by
  let b := (fst encStage S).fst'
  let f := (snd encStage S).snd'
  let fast := AffinePrivateDenialPair.SlackClosureExit.solve_poly.comp (b.prod f)
  let slow := ParityChain.decideLive_poly.comp (snd encStage S)
  let x := optionElimWithInput (body := fun (_ : CoverEliminate.AffineFrame.Tape × AffineAbsorption.State) v => some v)
    fast slow ((optionSome encBool).comp (snd (encPair encStage S) encBool))
  refine x.of_enc_eq ?_
  intro p
  unfold attempt
  dsimp only [Function.comp_apply]
  cases AffinePrivateDenialPair.SlackClosureExit.solve p.1.1 p.2.2 <;> rfl

theorem solve_poly : ComputableInPolyTime solve S Out :=
  QuartetParity.solveUsing_poly (exit := attempt) attempt_poly

theorem sat_poly : ComputableInPolyTime sat C Out :=
  solve_poly.comp ((const (encOut := G) []).prod (id' (encIn := C)))

#print axioms attempt_sound
#print axioms solve_exact
#print axioms sat_exact
#print axioms attempt_poly
#print axioms solve_poly
#print axioms sat_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.SlackClosure
