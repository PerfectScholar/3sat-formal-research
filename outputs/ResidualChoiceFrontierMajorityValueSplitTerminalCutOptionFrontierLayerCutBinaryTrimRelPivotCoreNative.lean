import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotCore

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot

open SignedSharing (encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1850000

private abbrev E := encPair encNat encNat
private abbrev Q := encPair encForm E
private abbrev B := encBool
private abbrev O := encOption B

attribute [local irreducible] step trim Components.solve WireSeed.enrich WireSeed.solve

theorem step_bits (q : Query) : (Q (step q)).length ≤ (Q q).length := by
  have le := length_encList_sublist encTriple (step_sublist q)
  change (encForm (step q).1).length ≤ (encForm q.1).length at le
  simp only [Q,length_encPair,step_pins]
  omega

theorem core_poly : ComputableInPolyTime core Q Q := by
  let fuel := (length_list encTriple).comp (fst encForm E)
  let transition := step_poly.comp (snd Q Q)
  have loop := iterateWith_of_bounded_growth (step := fun (_ : Query) q => step q)
    (id' (encIn := Q)) fuel id' transition (PolyBounded.const 0)
    (fun (_ : Query) q => (step_bits q).trans (Nat.le_add_right _ _))
  exact (loop.comp trim_poly).of_enc_eq (fun _ => by unfold core; rfl)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q O := by
  have shortened := (Components.solve_poly cap).comp (core_poly.comp WireSeed.enrich_poly)
  have machine := optionElimWithInput (body := fun (_ : Query) (b : Bool) => some b)
    shortened (WireSeed.solve_poly cap) ((optionSome B).comp (snd Q B))
  exact machine.of_enc_eq (fun q => by cases h : Components.solve cap (core (WireSeed.enrich q)) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
