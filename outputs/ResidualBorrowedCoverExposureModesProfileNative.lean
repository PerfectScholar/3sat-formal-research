import ResidualBorrowedCoverExposureModes

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Ns := encList N
private abbrev Pick := encOption Js
private abbrev M := encPair Pick Pick
private abbrev Out := encOption M
private abbrev BF := encPair Y Js
private abbrev PX := encPair (encPair F BF) Ns
private abbrev Ask := encPair PX Ns
private abbrev Once := encPair PX Js
private abbrev Twice := encPair PX (encPair Js Js)

private theorem clash_cost :
    ComputableInPolyTime (fun p : Rows × (Nat × Nat) => clash p.1 p.2.1 p.2.2)
      (encPair F (encPair N N)) B := by
  let table := fst F (encPair N N)
  let pair := snd F (encPair N N)
  let left := pair.fst'.prod (const (encOut := B) false)
  let right := pair.snd'.prod (const (encOut := B) false)
  exact bool_or' (contains table (cons' left (cons' right (const []))))
    (contains table (cons' right (cons' left (const []))))

attribute [local irreducible] clash in
theorem exposure_poly :
    ComputableInPolyTime (fun p : Profile × List Job => exposure p.1 p.2) Once Ns := by
  let middle := encPair Once N
  let root := fst middle J
  let table := root.fst'.fst'.fst'.fst'
  let v := root.snd'
  let j := snd middle J
  let exactClash := clash_cost.comp (table.prod (v.prod j.fst'))
  let used := anyWithInput
    (test := fun (p : (Profile × List Job) × Nat) (j : Job) => clash p.1.1.1.1 p.2 j.1)
    (fst Once N).snd' exactClash
  exact filterWithInput (test := fun (p : Profile × List Job) v => p.2.any fun j => clash p.1.1.1 v j.1)
    (fst PX Js).snd' used

attribute [local irreducible] clash in
theorem allowed_poly :
    ComputableInPolyTime (fun p : Profile × List Nat => allowed p.1 p.2) Ask Js := by
  let middle := encPair Ask J
  let root := fst middle N
  let table := root.fst'.fst'.fst'.fst'
  let v := snd middle N
  let j := root.snd'
  let exactClash := clash_cost.comp (table.prod (v.prod j.fst'))
  let denied := anyWithInput
    (test := fun (p : (Profile × List Nat) × Job) v => clash p.1.1.1.1 v p.2.1)
    (fst Ask J).snd' exactClash
  exact filterWithInput (test := fun (p : Profile × List Nat) (j : Job) => !p.2.any fun v => clash p.1.1.1 v j.1)
    (fst PX Ns).fst'.snd'.snd' (bool_not.comp denied)

attribute [local irreducible] fullPick allowed in
theorem try_pins_poly :
    ComputableInPolyTime (fun p : Profile × List Nat => tryPins p.1 p.2) Ask Pick :=
  full_pick_poly.comp ((fst PX Ns).fst'.snd'.fst'.prod allowed_poly)

attribute [local irreducible] tryPins in
private theorem add_pin_poly :
    ComputableInPolyTime (fun p : (Profile × List Nat) × Nat => addPin p.1.1 p.1.2 p.2)
      (encPair Ask N) Ns := by
  let root := fst Ask N
  let new := cons' (snd Ask N) root.snd'
  let checked := optionIsSome (try_pins_poly.comp (root.fst'.prod new))
  exact checked.ite new root.snd'

attribute [local irreducible] tryPins in
private theorem add_pin_growth (p : Profile) (vs : List Nat) (v : Nat) :
    (Ns (addPin p vs v)).length ≤ (Ns vs).length + (2 * (N v).length + 1) := by
  unfold addPin
  split
  · simp only [Ns,encList_cons,List.length_append,length_frame]
    omega
  · omega

attribute [local irreducible] addPin in
theorem greed_poly :
    ComputableInPolyTime (fun p : Profile × List Nat => greed p.1 p.2) Ask Ns := by
  apply foldlWithInput_of_bounded_growth (list := fun (p : Profile × List Nat) => p.1.2)
    (init := Prod.snd) (step := fun (p : Profile × List Nat) pins v => addPin p.1 pins v) (snd PX Ns)
  · let front := fst (encPair Ask Ns) N
    let step := add_pin_poly.comp ((front.fst'.fst'.prod front.snd').prod (snd (encPair Ask Ns) N))
    exact ⟨(fst PX Ns).snd',step,inferInstance,inferInstance⟩
  · refine ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
    intro p pins v hv
    have bit : (N v).length ≤ ((encPair PX Ns) p).length :=
      (length_le_encList_of_mem N hv).trans
        ((length_le_encPair_right (encPair F BF) Ns p.1).trans (length_le_encPair_left PX Ns p))
    exact (add_pin_growth p.1 pins v).trans (by omega)

attribute [local irreducible] tryPins greed in
theorem minimal_pick_poly :
    ComputableInPolyTime (fun p : Profile × List Nat => minimalPick p.1 p.2) Ask Pick :=
  (optionIsSome try_pins_poly).ite (try_pins_poly.comp ((fst PX Ns).prod greed_poly)) (const none)

attribute [local irreducible] exposure minimalPick in
private theorem second_pick_poly :
    ComputableInPolyTime (fun p : Profile × List Job => secondPick p.1 p.2) Once Pick := by
  let head := fst Once N
  let one := cons' (snd Once N) (const [])
  let attempt := minimal_pick_poly.comp (head.fst'.prod one)
  exact findSome_poly (offer := fun (p : Profile × List Job) v => minimalPick p.1 [v])
    exposure_poly attempt

attribute [local irreducible] exposure tryPins in
private theorem third_test_poly :
    ComputableInPolyTime (fun p : Profile × (List Job × List Job) => thirdTest p.1 p.2.1 p.2.2)
      Twice B := by
  let haveV := encPair Twice N
  let withBoth := fst haveV N
  let p := withBoth.fst'.fst'
  let v := withBoth.snd'
  let w := snd haveV N
  let pair := cons' v (cons' w (const []))
  let test := optionIsSome (try_pins_poly.comp (p.prod pair))
  let root := fst Twice N
  let covered := exposure_poly.comp (root.fst'.prod root.snd'.snd')
  let inner := anyWithInput (test := fun (p : (Profile × (List Job × List Job)) × Nat) w =>
    (tryPins p.1.1 [p.2,w]).isSome) covered test
  let first := exposure_poly.comp ((fst PX (encPair Js Js)).prod (snd PX (encPair Js Js)).fst')
  exact anyWithInput (test := fun (p : Profile × (List Job × List Job)) v =>
    (exposure p.1 p.2.2).any fun w => (tryPins p.1 [v,w]).isSome) first inner

attribute [local irreducible] thirdTest in
private theorem if_two_poly :
    ComputableInPolyTime (fun p : (Profile × List Job) × List Job =>
      if thirdTest p.1.1 p.1.2 p.2 then none else some (some p.1.2,some p.2))
      (encPair Once Js) Out := by
  let root := fst Once Js
  let first := root.snd'
  let second := snd Once Js
  let checked := third_test_poly.comp (root.fst'.prod (first.prod second))
  let both := ((optionSome Js).comp first).prod ((optionSome Js).comp second)
  exact checked.ite (const none) ((optionSome M).comp both)

attribute [local irreducible] secondPick thirdTest in
private theorem if_one_poly :
    ComputableInPolyTime (fun p : Profile × List Job =>
      match secondPick p.1 p.2 with
      | none => some (some p.2,none)
      | some second => if thirdTest p.1 p.2 second then none else some (some p.2,some second))
      Once Out := by
  let single := ((optionSome Js).comp (snd PX Js)).prod (const (encOut := Pick) none)
  let branch := optionElimWithInput
    (body := fun (p : Profile × List Job) second =>
      if thirdTest p.1 p.2 second then none else some (some p.2,some second))
    second_pick_poly ((optionSome M).comp single) if_two_poly
  apply branch.of_enc_eq
  intro p
  cases secondPick p.1 p.2 <;> rfl

attribute [local irreducible] minimalPick secondPick thirdTest in
theorem profile_modes_poly : ComputableInPolyTime profileModes PX Out := by
  let first := minimal_pick_poly.comp (id'.prod (const []))
  let branch := optionElimWithInput
    (body := fun p first =>
      match secondPick p first with
      | none => some (some first,none)
      | some second => if thirdTest p first second then none else some (some first,some second))
    first (const (some (none,none))) if_one_poly
  apply branch.of_enc_eq
  intro p
  unfold profileModes
  change Out (match minimalPick p [] with
    | none => some (none,none)
    | some first => match secondPick p first with
      | none => some (some first,none)
      | some second => if thirdTest p first second then none else some (some first,some second)) =
    Out (Option.elim (minimalPick p []) (some (none,none)) fun first =>
      match secondPick p first with
      | none => some (some first,none)
      | some second => if thirdTest p first second then none else some (some first,some second))
  cases minimalPick p [] <;> rfl

attribute [local irreducible] disagrees in
private theorem incompatible_poly :
    ComputableInPolyTime (fun p : Rows × (List Job × List Job) => incompatible p.1 p.2.1 p.2.2)
      (encPair F (encPair Js Js)) B := by
  let root := encPair F (encPair Js Js)
  let left := encPair root J
  let args := fst left J
  let y := snd left J
  let test := disagrees_poly.comp ((args.fst'.fst'.prod args.snd').prod y)
  let inner := anyWithInput (test := fun (p : (Rows × (List Job × List Job)) × Job) b =>
    disagrees p.1.1 p.2 b) (fst root J).snd'.snd' test
  exact anyWithInput (test := fun (p : Rows × (List Job × List Job)) a =>
    p.2.2.any (disagrees p.1 a)) (snd F (encPair Js Js)).fst' inner

attribute [local irreducible] incompatible in
private theorem guard_modes_poly :
    ComputableInPolyTime (fun p : Profile × Modes =>
      if !(incompatible p.1.1.1 (p.2.1.getD []) (p.2.1.getD []) ||
           incompatible p.1.1.1 (p.2.2.getD []) (p.2.2.getD []))
      then some p.2 else none) (encPair PX M) Out := by
  let table := (fst PX M).fst'.fst'
  let m := snd PX M
  let a := optionGetDWithInput m.fst' (const [])
  let b := optionGetDWithInput m.snd' (const [])
  let badFirst := incompatible_poly.comp (table.prod (a.prod a))
  let badSecond := incompatible_poly.comp (table.prod (b.prod b))
  exact (bool_not.comp (bool_or' badFirst badSecond)).ite ((optionSome M).comp m) (const none)

attribute [local irreducible] profileModes incompatible in
theorem safe_profile_modes_poly : ComputableInPolyTime safeProfileModes PX Out := by
  let run := optionElimWithInput (body := fun (p : Profile) m =>
    if !(incompatible p.1.1 (m.1.getD []) (m.1.getD []) || incompatible p.1.1 (m.2.getD []) (m.2.getD []))
    then some m else none) profile_modes_poly (const none) guard_modes_poly
  apply run.of_enc_eq
  intro p
  unfold safeProfileModes
  cases profileModes p with
  | none => rfl
  | some m =>
    change Out (Option.filter _ (some m)) = Out (if _ then some m else none)
    rfl

#print axioms exposure_poly
#print axioms try_pins_poly
#print axioms greed_poly
#print axioms minimal_pick_poly
#print axioms profile_modes_poly
#print axioms safe_profile_modes_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure
