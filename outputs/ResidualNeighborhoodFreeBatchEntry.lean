import ResidualNeighborhoodFreeBatchNative
import ResidualTwoTerminalFreeBatchEntry
import ResidualTwoTerminalEntry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.FourReturn.PairedPivot.OneBoundary.TwoBoundary.Neighborhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000

def attemptCNF (width cap : Nat) (f : CNF Nat) : Option Bool :=
  let g := TwoTerminal.NeighborhoodBatch.run width cap f
  if Decidable.decide (g.length < f.length) then TwoTerminal.finishBinary g else none

attribute [local irreducible] TwoTerminal.NeighborhoodBatch.run TwoTerminal.finishBinary in
theorem attemptCNF_sound {width cap : Nat} {f : CNF Nat} {b : Bool} (out : attemptCNF width cap f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases small : (TwoTerminal.NeighborhoodBatch.run width cap f).length < f.length
  · have result : TwoTerminal.finishBinary (TwoTerminal.NeighborhoodBatch.run width cap f) = some b := by
      simpa [attemptCNF,small] using out
    exact (TwoTerminal.finishBinary_sound result).trans (TwoTerminal.NeighborhoodBatch.run_sat width cap f)
  · simp [attemptCNF,small] at out

def attempt (width cap : Nat) (q : Query) : Option Bool :=
  attemptCNF width cap (SignedQuotient.reduce (UnitGround.prepare q))

theorem attempt_sound {width cap : Nat} {q : Query} {b : Bool} (out : attempt width cap q = some b) : b = true ↔ Pinned q :=
  (attemptCNF_sound out).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

def solve (limit width cap : Nat) (q : Query) : Option Bool :=
  (attempt width cap q).elim (TwoBoundary.solve limit cap q) some

attribute [local irreducible] attempt TwoBoundary.solve in
theorem solve_sound {limit width cap : Nat} {q : Query} {b : Bool} (out : solve limit width cap q = some b) :
    b = true ↔ Pinned q := by
  cases first : attempt width cap q with
  | none => exact TwoBoundary.solve_sound (by simpa only [solve,first,Option.elim_none] using out)
  | some x =>
    have same := Option.some.inj (show some x = some b by simpa only [solve,first,Option.elim_some] using out)
    exact same ▸ attempt_sound first

attribute [local irreducible] attempt TwoBoundary.solve in
theorem solve_retains {limit width cap : Nat} {q : Query} {b : Bool}
    (old : TwoBoundary.solve limit cap q = some b) : solve limit width cap q = some b := by
  cases first : attempt width cap q with
  | none => simpa only [solve,first,Option.elim_none] using old
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_sound first).trans (TwoBoundary.solve_sound old).symm)
    simp only [solve,first,Option.elim_some,eq]

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

attribute [local irreducible] TwoTerminal.NeighborhoodBatch.run TwoTerminal.finishBinary in
theorem attemptCNF_poly (width cap : Nat) : ComputableInPolyTime (attemptCNF width cap) C O := by
  let len := length_list BatchBinary.encRow
  have run := TwoTerminal.NeighborhoodBatch.run_poly width cap
  have smaller := unary_lt' (len.comp run) len
  exact (smaller.ite ((TwoTerminal.finishBinary_poly).comp run) (const none)).of_enc_eq
    (fun _ => by unfold attemptCNF; rfl)

attribute [local irreducible] attemptCNF SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly (width cap : Nat) : ComputableInPolyTime (attempt width cap) encQuery O := by
  have first : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  exact ((attemptCNF_poly width cap).comp first).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt TwoBoundary.solve in
theorem solve_poly (limit width cap : Nat) : ComputableInPolyTime (solve limit width cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) (attempt_poly width cap) (TwoBoundary.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt width cap q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.FourReturn.PairedPivot.OneBoundary.TwoBoundary.Neighborhood
