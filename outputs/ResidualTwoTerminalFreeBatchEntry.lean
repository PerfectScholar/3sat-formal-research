import ResidualTwoTerminalFreeBatch
import ResidualOneTerminalBatchEntry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.FourReturn.PairedPivot.OneBoundary.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000

def attemptCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  let g := TwoTerminal.FreeBatch.run cap f
  if Decidable.decide (g.length < f.length) then OneBoundary.attemptCNF cap g else none

attribute [local irreducible] TwoTerminal.FreeBatch.run OneBoundary.attemptCNF in
theorem attemptCNF_sound {cap : Nat} {f : CNF Nat} {b : Bool} (out : attemptCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases small : (TwoTerminal.FreeBatch.run cap f).length < f.length
  · have result : OneBoundary.attemptCNF cap (TwoTerminal.FreeBatch.run cap f) = some b := by
      simpa [attemptCNF,small] using out
    exact (OneBoundary.attemptCNF_sound result).trans (TwoTerminal.FreeBatch.run_sat cap f)
  · simp [attemptCNF,small] at out

def attempt (cap : Nat) (q : Query) : Option Bool :=
  attemptCNF cap (SignedQuotient.reduce (UnitGround.prepare q))

theorem attempt_sound {cap : Nat} {q : Query} {b : Bool} (out : attempt cap q = some b) : b = true ↔ Pinned q :=
  (attemptCNF_sound out).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt cap q).elim (OneBoundary.solve limit cap q) some

attribute [local irreducible] attempt OneBoundary.solve in
theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (out : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases first : attempt cap q with
  | none => exact OneBoundary.solve_sound (by simpa only [solve,first,Option.elim_none] using out)
  | some x =>
    have same := Option.some.inj (show some x = some b by simpa only [solve,first,Option.elim_some] using out)
    exact same ▸ attempt_sound first

attribute [local irreducible] attempt OneBoundary.solve in
theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool}
    (old : OneBoundary.solve limit cap q = some b) : solve limit cap q = some b := by
  cases first : attempt cap q with
  | none => simpa only [solve,first,Option.elim_none] using old
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_sound first).trans (OneBoundary.solve_sound old).symm)
    simp only [solve,first,Option.elim_some,eq]

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

attribute [local irreducible] TwoTerminal.FreeBatch.run OneBoundary.attemptCNF in
theorem attemptCNF_poly (cap : Nat) : ComputableInPolyTime (attemptCNF cap) C O := by
  let len := length_list BatchBinary.encRow
  have run := TwoTerminal.FreeBatch.run_poly cap
  have smaller := unary_lt' (len.comp run) len
  exact (smaller.ite ((OneBoundary.attemptCNF_poly cap).comp run) (const none)).of_enc_eq
    (fun _ => by unfold attemptCNF; rfl)

attribute [local irreducible] attemptCNF SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) encQuery O := by
  have first : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  exact ((attemptCNF_poly cap).comp first).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt OneBoundary.solve in
theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) (attempt_poly cap) (OneBoundary.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt cap q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.FourReturn.PairedPivot.OneBoundary.TwoBoundary
