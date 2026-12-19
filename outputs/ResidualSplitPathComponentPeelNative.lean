import ResidualSplitPathComponentPeel
import ResidualSplitPathSubsumptionNative

namespace CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows)
open TwoTerminal.SignedIncidence (inside_poly)
open TwoTerminal.SignedIncidence.Components (discover_poly)

set_option maxHeartbeats 1300000

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Z := encList K
private abbrev Q := encPair C K

theorem full_poly : ComputableInPolyTime (fun p : CNF Nat × Names => full p.1 p.2) Q B := by
  have clauseCount := (length_list R).comp ((AutarkyProfile.dedup_poly R).comp TwoTerminal.localRows_poly)
  have nameCount := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp (snd C K))
  exact unary_le' clauseCount nameCount

theorem selected_poly : ComputableInPolyTime selected C Z :=
  filterWithInput (test := full) (discover_poly.comp (id'.prod inside_poly)) full_poly

attribute [local irreducible] selected in
theorem erase_poly : ComputableInPolyTime erase C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp selected_poly))

theorem reduced_poly : ComputableInPolyTime reduced C C :=
  erase_poly.comp PureSweep.sweep_poly

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) Subsumption.attempt_poly
    (Subsumption.attempt_poly.comp reduced_poly) ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel
