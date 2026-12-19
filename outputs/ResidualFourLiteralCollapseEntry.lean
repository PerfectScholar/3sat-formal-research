import ResidualFourLiteralCollapseNative
import ResidualFourLiteralReturnEntry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.FourReturn.PairedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000

def attemptCNF (f : CNF Nat) : Option Bool :=
  let g := FourLiteralCollapse.reduce f
  if Decidable.decide (g.length < f.length) then FourReturn.attemptCNF g else none

attribute [local irreducible] FourLiteralCollapse.reduce FourReturn.attemptCNF in
theorem attemptCNF_sound {f : CNF Nat} {b : Bool} (out : attemptCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases small : (FourLiteralCollapse.reduce f).length < f.length
  · have result : FourReturn.attemptCNF (FourLiteralCollapse.reduce f) = some b := by
      simpa [attemptCNF,small] using out
    exact (FourReturn.attemptCNF_sound result).trans (FourLiteralCollapse.reduce_sat f)
  · simp [attemptCNF,small] at out

def attempt (q : Query) : Option Bool :=
  attemptCNF (SignedQuotient.reduce (UnitGround.prepare q))

theorem attempt_sound {q : Query} {b : Bool} (out : attempt q = some b) : b = true ↔ Pinned q :=
  (attemptCNF_sound out).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt q).elim (FourReturn.solve limit cap q) some

attribute [local irreducible] attempt FourReturn.solve in
theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (out : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases first : attempt q with
  | none => exact FourReturn.solve_sound (by simpa only [solve,first,Option.elim_none] using out)
  | some x =>
    have same := Option.some.inj (show some x = some b by simpa only [solve,first,Option.elim_some] using out)
    exact same ▸ attempt_sound first

attribute [local irreducible] attempt FourReturn.solve in
theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool}
    (old : FourReturn.solve limit cap q = some b) : solve limit cap q = some b := by
  cases first : attempt q with
  | none => simpa only [solve,first,Option.elim_none] using old
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_sound first).trans (FourReturn.solve_sound old).symm)
    simp only [solve,first,Option.elim_some,eq]

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

attribute [local irreducible] FourLiteralCollapse.reduce FourReturn.attemptCNF in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O := by
  let len := length_list BatchBinary.encRow
  have smaller := unary_lt' (len.comp FourLiteralCollapse.reduce_poly) len
  exact (smaller.ite (FourReturn.attemptCNF_poly.comp FourLiteralCollapse.reduce_poly) (const none)).of_enc_eq
    (fun _ => by unfold attemptCNF; rfl)

attribute [local irreducible] attemptCNF SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly : ComputableInPolyTime attempt encQuery O := by
  have first : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  exact (attemptCNF_poly.comp first).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt FourReturn.solve in
theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) attempt_poly (FourReturn.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.FourReturn.PairedPivot
