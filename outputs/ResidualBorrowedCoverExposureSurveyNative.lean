import ResidualBorrowedCoverExposureSurvey
import ResidualBorrowedCoverSafeExposureCoreNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Masks := encList Ns
private abbrev R := BatchBinary.encRow
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Choices := encList Js
private abbrev ProfileEnc := encPair (encPair encCNF (encPair Y Js)) Ns
private abbrev Input := encPair ProfileEnc Choices
private abbrev Pick := encOption Js
private abbrev Probe := encOption Pick
private abbrev Answer := encOption (encPair B Choices)

private theorem add_pins_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => addPins p.1 p.2) (encPair Ns Ns) Masks := by
  let src := encPair Ns Ns
  let outer := fst src N
  let atom := snd src N
  let seen := anyWithInput (test := fun (p : List Nat × List Nat) v => p.1.contains v)
    (snd Ns Ns) (contains outer.fst' atom)
  let keep := cons' (snd Ns Ns) (const (encOut := Masks) [])
  let expand := mapWithInput (f := fun (p : List Nat × List Nat) n => n::p.2) (fst Ns Ns)
    (cons' atom outer.snd')
  exact seen.ite keep expand

attribute [local irreducible] addPins in
theorem pin_rows_poly (fuel : Nat) : ComputableInPolyTime (pinRows fuel) Masks Masks := by
  induction fuel with
  | zero => exact const [[]]
  | succ n ih =>
    let tail := listTail Ns
    let rest := ih.comp tail
    let first := headD (encA := Ns) (encL := Masks) []
    let each := add_pins_poly.comp ((first.comp (fst Masks Ns)).prod (snd Masks Ns))
    let grow := flatMapWithInput (f := fun (ms : List (List Nat)) p => addPins (ms.headD []) p) rest each
    let empty := (beq (id' (encIn := Masks)) (const []))
    let result := empty.ite (const [[]]) grow
    apply result.of_enc_eq
    intro ms
    cases ms <;> rfl

attribute [local irreducible] exposure safeMinimal findReply in
theorem more_poly : ComputableInPolyTime (fun p : Profile × BoardMenu => more p.1 p.2) Input Probe := by
  let raw := exposure_poly.comp ((fst Input Js).fst'.prod (snd Input Js))
  let masks := mapWithInput (f := fun (p : Profile × BoardMenu) xs => exposure p.1 xs) (snd ProfileEnc Choices) raw
  let pins := (pin_rows_poly 4).comp masks
  let query := safe_minimal_poly.comp ((fst Input Ns).fst'.prod (snd Input Ns))
  let replies := mapWithInput (f := fun (p : Profile × BoardMenu) ns => safeMinimal p.1 ns) pins query
  exact find_reply_poly.comp replies

attribute [local irreducible] more in
private theorem survey_step_poly {f : Profile × BoardMenu → Report}
    (step : ComputableInPolyTime f Input Answer) :
    ComputableInPolyTime (fun p : Profile × BoardMenu => Option.elim (more p.1 p.2) none fun reply =>
      Option.elim reply (some (true,p.2)) (fun xs => f (p.1,xs::p.2))) Input Answer := by
  let stage := encPair Input Pick
  let old := fst Input Pick
  let sealedResult := (optionSome (encPair B Choices)).comp ((const (encOut := B) true).prod old.snd')
  let src := fst stage Js
  let xs := snd stage Js
  let joined := cons' xs src.fst'.snd'
  let next := step.comp (src.fst'.fst'.prod joined)
  let check := optionElimWithInput
    (body := fun (p : (Profile × BoardMenu) × Option (List Job)) xs => f (p.1.1,xs::p.1.2))
    (snd Input Pick) sealedResult next
  exact optionElimWithInput
    (body := fun (p : Profile × BoardMenu) reply => Option.elim reply (some (true,p.2)) (fun xs => f (p.1,xs::p.2)))
    more_poly (const none) check

attribute [local irreducible] more in
theorem survey_poly (fuel : Nat) :
    ComputableInPolyTime (fun p : Profile × BoardMenu => survey p.1 fuel p.2) Input Answer := by
  induction fuel with
  | zero =>
    let found := (optionSome (encPair B Choices)).comp
      ((const (encOut := B) false).prod (snd ProfileEnc Choices))
    apply (survey_step_poly found).of_enc_eq
    intro p
    rw [survey]
    cases more p.1 p.2 with
    | none => rfl
    | some v => cases v <;> rfl
  | succ k ih =>
    apply (survey_step_poly ih).of_enc_eq
    intro p
    rw [survey]
    cases more p.1 p.2 with
    | none => rfl
    | some v => cases v <;> rfl

theorem survey_four_poly : ComputableInPolyTime surveyFour ProfileEnc Answer :=
  (survey_poly 4).comp (id'.prod (const (encOut := Choices) []))

#print axioms pin_rows_poly
#print axioms more_poly
#print axioms survey_poly
#print axioms survey_four_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey
