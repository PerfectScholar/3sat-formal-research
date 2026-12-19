import ResidualBorrowedCoverSafeExposure
import ResidualBorrowedCoverSafeExposureWitnessNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1350000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Ns := encList N
private abbrev BF := encPair Y Js
private abbrev ProfileEnc := encPair (encPair F BF) Ns
private abbrev PinsEnc := encOption Ns
private abbrev Ask := encPair ProfileEnc Ns
private abbrev Pick := encOption Js
private abbrev Reply := encOption Pick
private abbrev Replies := encList Reply
private abbrev M := encPair Pick Pick
private abbrev Out := encOption M
private abbrev Part := encPair ProfileEnc PinsEnc
private abbrev Once := encPair ProfileEnc Js
private abbrev Twice := encPair ProfileEnc (encPair Js Js)

attribute [local irreducible] learnedPlaced allowed in
theorem safe_try_poly : ComputableInPolyTime (fun p : Profile × List Nat => safeTry p.1 p.2) Ask Reply := by
  let root := (fst ProfileEnc Ns).fst'
  let table := root.fst'
  let n := root.snd'.fst'
  exact learned_placed_poly.comp ((table.prod n).prod allowed_poly)

attribute [local irreducible] safeTry in
private theorem pin_step_poly :
    ComputableInPolyTime (fun p : (Profile × Option (List Nat)) × Nat => safePinStep p.1.1 p.1.2 p.2)
      (encPair Part N) PinsEnc := by
  let before := encPair Part N
  let input := encPair before Ns
  let ctx := fst before Ns
  let p := ctx.fst'.fst'
  let v := ctx.snd'
  let pins := snd before Ns
  let new := cons' v pins
  let test := safe_try_poly.comp (p.prod new)
  let yes := optionIsSome (snd input Pick)
  let prior := fst input Pick
  let choose := yes.ite (new.comp prior) (pins.comp prior)
  let inBranch := optionMapWithInput
    (f := fun (p : ((Profile × Option (List Nat)) × Nat) × List Nat) reply =>
      if reply.isSome then p.1.2 :: p.2 else p.2) test choose
  let src := (fst Part N).snd'
  let select := optionElimWithInput
    (body := fun (p : (Profile × Option (List Nat)) × Nat) pins =>
      (safeTry p.1.1 (p.2::pins)).map fun reply => if reply.isSome then p.2::pins else pins)
    src (const none) inBranch
  apply select.of_enc_eq
  intro p
  unfold safePinStep
  cases p.1.2 <;> rfl

attribute [local irreducible] safeTry in
private theorem pin_growth (p : Profile) (s : Option (List Nat)) (v : Nat) :
    (PinsEnc (safePinStep p s v)).length ≤ (PinsEnc s).length + (2 * (N v).length + 1) := by
  cases s with
  | none => simp [safePinStep]
  | some pins =>
    unfold safePinStep
    cases hit : safeTry p (v::pins) with
    | none => simp [hit,PinsEnc,encOption_none,encOption_some]
    | some info =>
      cases info <;> simp only [Option.bind_some,hit,Option.map_some,Option.isSome,ite_true,
        Bool.false_eq_true,ite_false,PinsEnc,Ns,encOption_some,List.length_cons,encList_cons,List.length_append,length_frame] <;> omega

attribute [local irreducible] safePinStep in
theorem safe_greed_poly :
    ComputableInPolyTime (fun p : Profile × List Nat => safeGreed p.1 p.2) Ask PinsEnc := by
  apply foldlWithInput_of_bounded_growth (list := fun (p : Profile × List Nat) => p.1.2)
    (init := fun p => some p.2) (step := fun (p : Profile × List Nat) s v => safePinStep p.1 s v)
    ((optionSome Ns).comp (snd ProfileEnc Ns))
  · let root := fst (encPair Ask PinsEnc) N
    let next := pin_step_poly.comp ((root.fst'.fst'.prod root.snd').prod (snd (encPair Ask PinsEnc) N))
    exact ⟨(fst ProfileEnc Ns).snd',next,inferInstance,inferInstance⟩
  · refine ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
    intro p state v hv
    have size : (N v).length ≤ ((encPair ProfileEnc Ns) p).length :=
      (length_le_encList_of_mem N hv).trans
        ((length_le_encPair_right (encPair F BF) Ns p.1).trans (length_le_encPair_left ProfileEnc Ns p))
    have grown : ((encOption Ns) (safePinStep p.1 state v)).length ≤
        ((encOption Ns) state).length + (2 * (N v).length + 1) := pin_growth p.1 state v
    exact grown.trans (by omega)

attribute [local irreducible] safeTry safeGreed in
theorem safe_minimal_poly :
    ComputableInPolyTime (fun p : Profile × List Nat => safeMinimal p.1 p.2) Ask Reply := by
  let root := fst Ask Ns
  let call := safe_try_poly.comp (root.fst'.prod (snd Ask Ns))
  let resumeQuery := optionElimWithInput (body := fun (p : Profile × List Nat) pins => safeTry p.1 pins)
    safe_greed_poly (const none) call
  let fromSome := (optionIsSome (snd Ask Pick)).ite (resumeQuery.comp (fst Ask Pick)) (const (some none))
  let select := optionElimWithInput (body := fun (p : Profile × List Nat) r =>
    if r.isSome then Option.elim (safeGreed p.1 p.2) none (safeTry p.1) else some none)
    safe_try_poly (const none) fromSome
  apply select.of_enc_eq
  intro p
  change Reply (match safeTry p.1 p.2 with
    | none => none
    | some none => some none
    | some (some _) => (safeGreed p.1 p.2).bind (safeTry p.1)) =
      Reply (Option.elim (safeTry p.1 p.2) none fun r =>
        if r.isSome then Option.elim (safeGreed p.1 p.2) none (safeTry p.1) else some none)
  cases safeTry p.1 p.2 with
  | none => rfl
  | some r =>
    cases r with
    | none => rfl
    | some xs => cases safeGreed p.1 p.2 <;> rfl

private theorem get_reply_poly : ComputableInPolyTime (fun r : JobVerdict => r.getD none) Reply Pick :=
  optionGetDWithInput id' (const none)

private theorem finder_poly : ComputableInPolyTime (fun rs : List JobVerdict =>
    rs.findSome? (fun r => r.getD none)) Replies Pick :=
  findSome_poly (offer := fun (_ : List JobVerdict) r => r.getD none) id'
    (get_reply_poly.comp (snd Replies Reply))

theorem find_reply_poly : ComputableInPolyTime findReply Replies Reply := by
  let ready := allWithInput (test := fun (_ : List JobVerdict) r => r.isSome) id'
    (optionIsSome (snd Replies Reply))
  let accepted := (optionSome Pick).comp finder_poly
  exact (optionIsSome finder_poly).ite accepted (ready.ite (const (some none)) (const none))

attribute [local irreducible] exposure safeMinimal findReply in
private theorem safe_second_poly :
    ComputableInPolyTime (fun p : Profile × List Job => safeSecond p.1 p.2) Once Reply := by
  let root := fst Once N
  let pin := cons' (snd Once N) (const [])
  let test := safe_minimal_poly.comp (root.fst'.prod pin)
  let choices := mapWithInput (f := fun (p : Profile × List Job) v => safeMinimal p.1 [v])
    exposure_poly test
  exact find_reply_poly.comp choices

attribute [local irreducible] exposure safeTry findReply in
private theorem safe_third_poly :
    ComputableInPolyTime (fun p : Profile × (List Job × List Job) => safeThird p.1 p.2.1 p.2.2)
      Twice Reply := by
  let middle := encPair Twice N
  let ctx := fst middle N
  let p := ctx.fst'.fst'
  let left := ctx.snd'
  let right := snd middle N
  let forbidden := cons' left (cons' right (const []))
  let ask := safe_try_poly.comp (p.prod forbidden)
  let arg := fst Twice N
  let second := exposure_poly.comp (arg.fst'.prod arg.snd'.snd')
  let row := mapWithInput (f := fun (p : (Profile × (List Job × List Job)) × Nat) w =>
    safeTry p.1.1 [p.2,w]) second ask
  let first := exposure_poly.comp ((fst ProfileEnc (encPair Js Js)).prod (snd ProfileEnc (encPair Js Js)).fst')
  let all := flatMapWithInput (f := fun (p : Profile × (List Job × List Job)) v =>
    (exposure p.1 p.2.2).map fun w => safeTry p.1 [v,w]) first row
  exact find_reply_poly.comp all

attribute [local irreducible] safeThird in
private theorem when_two_poly :
    ComputableInPolyTime (fun p : (Profile × List Job) × List Job =>
      if safeThird p.1.1 p.1.2 p.2 == some none then some (some p.1.2,some p.2) else none)
      (encPair Once Js) Out := by
  let root := fst Once Js
  let a := root.snd'
  let b := snd Once Js
  let judged := safe_third_poly.comp (root.fst'.prod (a.prod b))
  let pair := ((optionSome Js).comp a).prod ((optionSome Js).comp b)
  exact (beq judged (const (encOut := Reply) (some none))).ite ((optionSome M).comp pair) (const none)

attribute [local irreducible] safeSecond safeThird in
private theorem when_one_poly :
    ComputableInPolyTime (fun p : Profile × List Job => match safeSecond p.1 p.2 with
      | none => none
      | some none => some (some p.2,none)
      | some (some second) =>
        if safeThird p.1 p.2 second == some none then some (some p.2,some second) else none) Once Out := by
  let input := encPair Once Pick
  let p := fst Once Pick
  let first := p.snd'
  let fixed := ((optionSome Js).comp first).prod (const (encOut := Pick) none)
  let ask := when_two_poly.comp ((fst input Js).fst'.prod (snd input Js))
  let branch := optionElimWithInput (body := fun (p : (Profile × List Job) × Option (List Job)) second =>
      if safeThird p.1.1 p.1.2 second == some none then some (some p.1.2,some second) else none)
    (snd Once Pick) ((optionSome M).comp fixed) ask
  let out := optionElimWithInput (body := fun (p : Profile × List Job) r =>
    Option.elim r (some (some p.2,none)) fun second =>
      if safeThird p.1 p.2 second == some none then some (some p.2,some second) else none)
    safe_second_poly (const none) branch
  apply out.of_enc_eq
  intro p
  cases safeSecond p.1 p.2 with
  | none => rfl
  | some r => cases r <;> rfl

attribute [local irreducible] safeMinimal safeSecond safeThird in
theorem certified_modes_poly : ComputableInPolyTime certifiedModes ProfileEnc Out := by
  let input := encPair ProfileEnc Pick
  let first := safe_minimal_poly.comp (id'.prod (const []))
  let branch := optionElimWithInput (body := fun (p : Profile × Option (List Job)) first =>
      match safeSecond p.1 first with
      | none => none
      | some none => some (some first,none)
      | some (some second) =>
        if safeThird p.1 first second == some none then some (some first,some second) else none)
    (snd ProfileEnc Pick) (const (some (none,none))) (when_one_poly.comp ((fst input Js).fst'.prod (snd input Js)))
  let selected := optionElimWithInput (body := fun (p : Profile) r =>
      Option.elim r (some (none,none)) fun first =>
        match safeSecond p first with
        | none => none
        | some none => some (some first,none)
        | some (some second) =>
          if safeThird p first second == some none then some (some first,some second) else none)
    first (const none) branch
  apply selected.of_enc_eq
  intro p
  change Out (match safeMinimal p [] with
    | none => none
    | some none => some (none,none)
    | some (some first) =>
      match safeSecond p first with
      | none => none
      | some none => some (some first,none)
      | some (some second) =>
        if safeThird p first second == some none then some (some first,some second) else none) =
    Out (Option.elim (safeMinimal p []) none fun r =>
      Option.elim r (some (none,none)) fun first =>
        match safeSecond p first with
        | none => none
        | some none => some (some first,none)
        | some (some second) =>
          if safeThird p first second == some none then some (some first,some second) else none)
  cases safeMinimal p [] with
  | none => rfl
  | some r => cases r <;> rfl

#print axioms safe_try_poly
#print axioms safe_greed_poly
#print axioms safe_minimal_poly
#print axioms certified_modes_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe
