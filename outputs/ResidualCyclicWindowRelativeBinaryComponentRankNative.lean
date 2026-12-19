import ResidualCyclicWindowRelativeBinaryComponentRank

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ComponentRank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineFrameConsequences (hull hull_poly)
open AffineRelativeBasis (solveRank_poly)
open BinaryTorsoPath.Mixed (orElse_poly)
open CanonicalResidual.PinSummary.ExteriorScope

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev O := encOption encBool

private theorem enriched_poly :
    ComputableInPolyTime (fun p : State × XORSAT.System => enriched p.1 p.2) (encPair S G) S :=
  (listAppend' (fst S G).fst' (snd S G)).prod (fst S G).snd'

attribute [local irreducible] enriched in
theorem pieces_poly :
    ComputableInPolyTime (fun p : State × XORSAT.System => pieces p.1 p.2) (encPair S G) (encList S) :=
  AffineObservationRank.Components.pieces_poly.comp enriched_poly

attribute [local irreducible] pieces AffineRelativeBasis.solveRank in
theorem solveParts_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × XORSAT.System => solveParts cap p.1 p.2) (encPair S G) O :=
  GuardFactor.collect_poly.comp ((map (solveRank_poly cap)).comp pieces_poly)

attribute [local irreducible] solveParts AffineFrameRankOne.check in
theorem decideGiven_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × XORSAT.System => decideGiven cap p.1 p.2) (encPair S G) O := by
  let ready := (snd S G).prod (fst S G).fst'
  exact orElse_poly (AffineFrameRankOne.check_poly.comp ready) (solveParts_poly cap)

attribute [local irreducible] decideGiven hull FrameClosure.closedState in
private theorem finishMixed_poly (cap : Nat) : ComputableInPolyTime (finishMixed cap) S O :=
  ((decideGiven_poly cap).comp (id'.prod (hull_poly.comp (snd G F)))).comp FrameClosure.closedState_poly

attribute [local irreducible] finishMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite (finishMixed_poly cap) (const none)

#print axioms pieces_poly
#print axioms solveParts_poly
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ComponentRank
