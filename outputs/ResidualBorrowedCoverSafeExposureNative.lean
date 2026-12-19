import ResidualBorrowedCoverSafeExposureSolver
import ResidualBorrowedCoverSafeExposureCoreNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Es := encList (encPair N N)
private abbrev Ns := encList N
private abbrev Q := encPair F (encPair Ns Js)
private abbrev Pick := encOption Js
private abbrev M := encPair Pick Pick
private abbrev PX := encPair (encPair F (encPair Y Js)) Ns
private abbrev Context := encPair Q Es
private abbrev Part := encPair Context N
private abbrev Values := encOption Ns
private abbrev Out := encOption Values
private abbrev Work := encPair Q Q

attribute [local irreducible] safeProfileModes certifiedModes in
theorem chosen_modes_poly : ComputableInPolyTime chosenModes PX (encOption M) := by
  let select := optionElimWithInput (body := fun (_ : Profile) m => some m)
    safe_profile_modes_poly certified_modes_poly ((optionSome M).comp (snd PX M))
  apply select.of_enc_eq
  intro p
  change (encOption M) (match safeProfileModes p with
    | some m => some m
    | none => certifiedModes p) = (encOption M) (Option.elim (safeProfileModes p) (certifiedModes p) some)
  cases safeProfileModes p <;> rfl

attribute [local irreducible] chosenModes in
private theorem kept_options_poly : ComputableInPolyTime keptOptions PX Js := by
  let m := snd PX M
  let left := optionGetDWithInput m.fst' (const [])
  let right := optionGetDWithInput m.snd' (const [])
  let branch := optionElimWithInput (body := fun (_ : Profile) m => m.1.getD [] ++ m.2.getD [])
    chosen_modes_poly (fst (encPair F (encPair Y Js)) Ns).snd'.snd' (listAppend' left right)
  apply branch.of_enc_eq
  intro p
  change Js (match chosenModes p with
    | none => p.1.2.2
    | some m => m.1.getD [] ++ m.2.getD []) =
      Js (Option.elim (chosenModes p) p.1.2.2 fun m => m.1.getD [] ++ m.2.getD [])
  cases chosenModes p <;> rfl

attribute [local irreducible] groups resourceLabels keptOptions blockProfile in
private theorem certified_options_poly :
    ComputableInPolyTime (fun q : Query =>
      (groups (resourceLabels q) q.2.1).flatMap fun g => keptOptions (blockProfile q (resourceLabels q) g))
      Q Js := by
  let buckets := groups_poly.comp ((snd Q Es).prod (fst Q Es).snd'.fst')
  let gather := flatMapWithInput (f := fun (p : Query × Edges) g => keptOptions (blockProfile p.1 p.2 g))
    buckets (kept_options_poly.comp block_profile_poly)
  exact gather.comp (id'.prod resource_labels_poly)

attribute [local irreducible] resourceLabels groups keptOptions blockProfile in
theorem compress_certified_poly : ComputableInPolyTime compressCertified Q Q := by
  let table := fst F (encPair Ns Js)
  let rows := (snd F (encPair Ns Js)).fst'
  let live := (snd F (encPair Ns Js)).snd'
  let chosen := certified_options_poly.comp (fst Q J)
  let job := snd Q J
  let remain := filterWithInput (test := fun (q : Query) (j : Job) =>
    ((groups (resourceLabels q) q.2.1).flatMap fun g => keptOptions (blockProfile q (resourceLabels q) g)).contains j)
    live (contains chosen job)
  exact table.prod (rows.prod remain)

attribute [local irreducible] runClosed runExposure in
private theorem dispatch_certified_poly :
    ComputableInPolyTime (fun p : Query × Query => dispatchCertified p.1 p.2) Work Out := by
  let original := fst Q Q
  let reduced := snd Q Q
  let countOld := (length_list J).comp original.snd'.snd'
  let countNew := (length_list J).comp reduced.snd'.snd'
  let progressed := unary_lt' countNew countOld
  let old := run_exposure_poly.comp original
  let step := run_closed_poly.comp reduced
  let ifNew := optionElimWithInput (body := fun (_ : Query × Query) v => some v)
    step old ((optionSome Values).comp (snd Work Values))
  have choose : ComputableInPolyTime (fun p : Query × Query =>
      match runClosed p.2 with
      | none => runExposure p.1
      | some v => some v) Work Out := by
    apply ifNew.of_enc_eq
    intro p
    change Out (match runClosed p.2 with
      | none => runExposure p.1
      | some v => some v) = Out (Option.elim (runClosed p.2) (runExposure p.1) some)
    cases runClosed p.2 <;> rfl
  exact progressed.ite choose old

attribute [local irreducible] dispatchCertified compressCertified in
theorem run_certified_exposure_poly : ComputableInPolyTime runCertifiedExposure Q Out :=
  dispatch_certified_poly.comp (id'.prod compress_certified_poly)

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runCertifiedExposure close catalogue in
theorem solve_certified_exposure_poly : ComputableInPolyTime solveCertifiedExposure F Out := by
  let table := ChainMatching.Resources.collisionTable_poly
  let prepared := (table.prod count_poly).prod catalogue_poly
  let live := close_poly.comp prepared
  exact legal_poly.ite (run_certified_exposure_poly.comp (table.prod (inventory_poly.prod live))) (const none)


#print axioms chosen_modes_poly
#print axioms compress_certified_poly
#print axioms run_certified_exposure_poly
#print axioms solve_certified_exposure_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe
