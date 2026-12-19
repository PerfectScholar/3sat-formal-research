import ResidualBorrowedCoverTwoModes

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 980000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Pick := encOption Js
private abbrev M := encPair Pick Pick
private abbrev Out := encOption M
private abbrev BoardEnc := encPair Y Js
private abbrev Once := encPair BoardEnc Js
private abbrev Twice := encPair BoardEnc (encPair Js Js)
private abbrev Args := encPair (encPair Js Js) J

private theorem avoiding_poly :
    ComputableInPolyTime (fun p : List Job × List Job => avoiding p.1 p.2) (encPair Js Js) Js := by
  let banned := (fst (encPair Js Js) J).snd'
  let j := snd (encPair Js Js) J
  exact filterWithInput (test := fun (p : List Job × List Job) j => !p.2.contains j)
    (fst Js Js) (bool_not.comp (contains banned j))

attribute [local irreducible] maximum in
theorem full_pick_poly :
    ComputableInPolyTime (fun p : FilteredBoard => fullPick p.1 p.2) BoardEnc Pick := by
  let best := maximum_poly.comp (snd Y Js)
  let count := (length_list J).comp best
  exact (beq count (fst Y Js)).ite ((optionSome Js).comp best) (const none)

attribute [local irreducible] fullPick avoiding in
theorem alternate_poly :
    ComputableInPolyTime (fun p : FilteredBoard × List Job => alternate p.1.1 p.1.2 p.2) Once Pick := by
  let args := fst Once J
  let a := snd Once J
  let bans := cons' a (const [])
  let remaining := avoiding_poly.comp (args.fst'.snd'.prod bans)
  let retried := full_pick_poly.comp (args.fst'.fst'.prod remaining)
  exact findSome_poly (offer := fun (p : FilteredBoard × List Job) a =>
    fullPick p.1.1 (avoiding p.1.2 [a])) (snd BoardEnc Js) retried

attribute [local irreducible] fullPick avoiding in
theorem has_third_poly :
    ComputableInPolyTime (fun p : FilteredBoard × (List Job × List Job) =>
      hasThird p.1.1 p.1.2 p.2.1 p.2.2) Twice B := by
  let withA := encPair Twice J
  let input := fst withA J
  let board := input.fst'.fst'
  let a := input.snd'
  let b := snd withA J
  let bans := cons' a (cons' b (const []))
  let allowed := avoiding_poly.comp (board.snd'.prod bans)
  let picked := full_pick_poly.comp (board.fst'.prod allowed)
  let sufficient := optionIsSome picked
  let inner := anyWithInput (test := fun (p : (FilteredBoard × (List Job × List Job)) × Job) b =>
      (fullPick p.1.1.1 (avoiding p.1.1.2 [p.2,b])).isSome)
    (fst Twice J).snd'.snd' sufficient
  exact anyWithInput (test := fun (p : FilteredBoard × (List Job × List Job)) a =>
      p.2.2.any fun b => (fullPick p.1.1 (avoiding p.1.2 [a,b])).isSome)
    (snd BoardEnc (encPair Js Js)).fst' inner

attribute [local irreducible] hasThird in
private theorem respond_to_two_poly :
    ComputableInPolyTime (fun p : (FilteredBoard × List Job) × List Job =>
      if hasThird p.1.1.1 p.1.1.2 p.1.2 p.2 then none else some (some p.1.2,some p.2))
      (encPair Once Js) Out := by
  let root := fst Once Js
  let first := root.snd'
  let second := snd Once Js
  let checked := has_third_poly.comp (root.fst'.prod (first.prod second))
  let both := ((optionSome Js).comp first).prod ((optionSome Js).comp second)
  exact checked.ite (const none) ((optionSome M).comp both)

attribute [local irreducible] alternate hasThird in
private theorem respond_to_one_poly :
    ComputableInPolyTime (fun p : FilteredBoard × List Job =>
      match alternate p.1.1 p.1.2 p.2 with
      | none => some (some p.2,none)
      | some second => if hasThird p.1.1 p.1.2 p.2 second then none else some (some p.2,some second))
      Once Out := by
  let single := ((optionSome Js).comp (snd BoardEnc Js)).prod (const (encOut := Pick) none)
  let branch := optionElimWithInput
    (body := fun (p : FilteredBoard × List Job) second =>
      if hasThird p.1.1 p.1.2 p.2 second then none else some (some p.2,some second))
    alternate_poly ((optionSome M).comp single) respond_to_two_poly
  apply branch.of_enc_eq
  intro p
  cases alternate p.1.1 p.1.2 p.2 <;> rfl

attribute [local irreducible] fullPick alternate hasThird in
theorem classify_modes_poly :
    ComputableInPolyTime (fun p : FilteredBoard => classifyModes p.1 p.2) BoardEnc Out := by
  let branch := optionElimWithInput
    (body := fun (p : FilteredBoard) first =>
      match alternate p.1 p.2 first with
      | none => some (some first,none)
      | some second => if hasThird p.1 p.2 first second then none else some (some first,some second))
    full_pick_poly (const (some (none,none))) respond_to_one_poly
  apply branch.of_enc_eq
  intro p
  unfold classifyModes
  cases fullPick p.1 p.2 <;> rfl

#print axioms full_pick_poly
#print axioms alternate_poly
#print axioms has_third_poly
#print axioms classify_modes_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes
