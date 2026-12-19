import ResidualWideRelativeColourTwinCoreNative
import ResidualWideRelativeColourCNFCompile

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold.OpenTwinQuotient
open ColourApexFold.SquareParityPadding (fromStandard_scoped)

theorem collapsed_attack_state_exact (f : CNF Nat) :
    PhaseJoin.AffineClauseVolume.Satisfiable (state (collapsedAttack f)) ↔ f.Satisfiable :=
  (scoped_state_models (collapse_scoped (fromStandard_scoped _))).trans (collapsed_attack_exact f)

def collapsedRaw (f : CNF Nat) : CNF Nat := CNFInput.encode (collapsedAttack f)

theorem collapsed_raw_exact (f : CNF Nat) : (collapsedRaw f).Satisfiable ↔ f.Satisfiable :=
  (CNFInput.encode_exact _).trans (collapsed_attack_state_exact f)

theorem collapsed_raw_width (f : CNF Nat) : ∀ r ∈ collapsedRaw f,r.length ≤ 3 :=
  CNFInput.encode_width _

theorem collapsed_raw_poly : ComputableInPolyTime collapsedRaw encCNF encCNF :=
  CNFInput.encode_poly.comp collapsed_attack_poly

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
