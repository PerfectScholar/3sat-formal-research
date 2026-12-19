import ResidualBorrowedCoverExposureBoard
import ResidualBorrowedCoverExposureSurveyNative
import ResidualModeProjectionNativeSolveBinary
import ResidualBorrowedCoverSafeExposureNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding (Choice choicePairs)
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed (solve_squared_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1850000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Menu := encList Js
private abbrev OptMenu := encOption Menu
private abbrev Tag := encPair N Menu
private abbrev Tags := encList Tag
private abbrev SurveyTag := encPair N OptMenu
private abbrev SurveyTags := encList SurveyTag
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev Q := encPair F (encPair Ns Js)
private abbrev PX := encPair (encPair F (encPair Y Js)) Ns
private abbrev Scope := encPair Q Es
private abbrev Pick := encOption Js
private abbrev C := encPair B B
private abbrev CC := encPair C C
private abbrev Relation := encList CC
private abbrev Constraint := encPair (encPair N N) Relation
private abbrev Square := encPair Ns (encList Constraint)
private abbrev Result := encOption B

private theorem select_poly :
    ComputableInPolyTime (fun p : BoardMenu × Choice => select p.1 p.2) (encPair Menu C) Pick := by
  have number : ComputableInPolyTime choiceNumber C Y := .of_finite _
  exact getElem? (fst Menu C) (number.comp (snd Menu C))

private theorem clash_between_poly :
    ComputableInPolyTime (fun p : (Rows × List Job) × List Job => incompatible p.1.1 p.1.2 p.2)
      (encPair (encPair F Js) Js) B := by
  let src := encPair (encPair F Js) Js
  let arg := encPair src J
  let p := fst arg J
  let one := disagrees_poly.comp ((p.fst'.fst'.fst'.prod p.snd').prod (snd arg J))
  let anyY := anyWithInput (test := fun (p : ((Rows × List Job) × List Job) × Job) y => disagrees p.1.1.1 p.2 y)
    (fst src J).snd' one
  exact anyWithInput (test := fun (p : (Rows × List Job) × List Job) x => p.2.any (disagrees p.1.1 x))
    (fst (encPair F Js) Js).snd' anyY

attribute [local irreducible] select incompatible in
private theorem accept_poly :
    ComputableInPolyTime (fun p : ((Rows × BoardMenu) × BoardMenu) × (Choice × Choice) =>
      acceptedPair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) (encPair (encPair (encPair F Menu) Menu) CC) B := by
  let input := encPair (encPair (encPair F Menu) Menu) CC
  let banks := fst (encPair (encPair F Menu) Menu) CC
  let bits := snd (encPair (encPair F Menu) Menu) CC
  let l := select_poly.comp (banks.fst'.snd'.prod bits.fst')
  let r := select_poly.comp (banks.snd'.prod bits.snd')
  let withL := encPair input Js
  let p := fst withL Js
  let clash := clash_between_poly.comp ((p.fst'.fst'.fst'.fst'.prod p.snd').prod (snd withL Js))
  let both := optionElimWithInput
    (body := fun (p : (((Rows × BoardMenu) × BoardMenu) × (Choice × Choice)) × List Job) ys =>
      !incompatible p.1.1.1.1 p.2 ys)
    (r.comp (fst input Js)) (const false) (bool_not.comp clash)
  let out := optionElimWithInput
    (body := fun (p : ((Rows × BoardMenu) × BoardMenu) × (Choice × Choice)) xs =>
      Option.elim (select p.1.2 p.2.2) false fun ys => !incompatible p.1.1.1 xs ys)
    l (const false) both
  apply out.of_enc_eq
  intro p
  change B (acceptedPair p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) =
    B (Option.elim (select p.1.1.2 p.2.1) false fun xs =>
      Option.elim (select p.1.2 p.2.2) false fun ys => !incompatible p.1.1.1 xs ys)
  unfold acceptedPair
  cases select p.1.1.2 p.2.1 <;> cases select p.1.2 p.2.2 <;> rfl

attribute [local irreducible] acceptedPair in
private theorem paired_poly :
    ComputableInPolyTime (fun p : (Rows × Entry) × Entry => paired p.1.1 p.1.2 p.2)
      (encPair (encPair F Tag) Tag) Constraint := by
  let header := encPair F Tag
  let frame := encPair header Tag
  let src := fst frame CC
  let table := src.fst'.fst'
  let a := src.fst'.snd'.snd'
  let b := src.snd'.snd'
  let check := accept_poly.comp (((table.prod a).prod b).prod (snd frame CC))
  let keep := filterWithInput (test := fun (p : (Rows × Entry) × Entry) (c : Choice × Choice) =>
    acceptedPair p.1.1 p.1.2.2 p.2.2 c.1 c.2) (const (encOut := Relation) choicePairs) check
  let names := ((fst header Tag).snd'.fst').prod (snd header Tag).fst'
  exact names.prod keep

attribute [local irreducible] paired in
theorem square_poly :
    ComputableInPolyTime (fun p : Rows × List Entry => square p.1 p.2) (encPair F Tags) Square := by
  let plan := encPair F Tags
  let selected := encPair plan Tag
  let seed := fst selected Tag
  let test := paired_poly.comp ((seed.fst'.fst'.prod seed.snd').prod (snd selected Tag))
  let row := mapWithInput (f := fun (p : (Rows × List Entry) × Entry) e => paired p.1.1 p.2 e)
    (fst plan Tag).snd' test
  let all := flatMapWithInput (f := fun (p : Rows × List Entry) e => p.2.map (paired p.1 e))
    (snd F Tags) row
  exact ((map (fst N Menu)).comp (snd F Tags)).prod all

attribute [local irreducible] surveyFour in
private theorem closed_menu_poly : ComputableInPolyTime closedMenu PX OptMenu := by
  let reply := encPair B Menu
  let r := snd PX reply
  let decided := r.fst'.ite ((optionSome Menu).comp r.snd') (const none)
  let out := optionElimWithInput (body := fun (_ : Profile) r => if r.1 then some r.2 else none)
    survey_four_poly (const none) decided
  apply out.of_enc_eq
  intro p
  unfold closedMenu
  cases surveyFour p <;> rfl

attribute [local irreducible] blockProfile closedMenu resourceLabels groups in
theorem collect_poly : ComputableInPolyTime collect Q SurveyTags := by
  let buckets := groups_poly.comp ((snd Q Es).prod (fst Q Es).snd'.fst')
  let entries := mapWithInput (f := fun (p : Query × Edges) g => labelMenu p.1 p.2 g)
    buckets ((snd Scope N).prod (closed_menu_poly.comp block_profile_poly))
  exact entries.comp (id'.prod resource_labels_poly)

private theorem complete_poly : ComputableInPolyTime complete SurveyTags B :=
  allWithInput id' (optionIsSome (snd SurveyTags SurveyTag).snd')

private theorem empty_menu_poly : ComputableInPolyTime emptyMenu SurveyTags B :=
  anyWithInput id' (beq (snd SurveyTags SurveyTag).snd' (const (encOut := OptMenu) (some [])))

private theorem menus_poly : ComputableInPolyTime menusOf SurveyTags Tags := by
  let read := optionGetDWithInput (snd N OptMenu) (const (encOut := Menu) [])
  exact map ((fst N OptMenu).prod read)

attribute [local irreducible] emptyMenu complete menusOf square in
private theorem decide_plan_poly :
    ComputableInPolyTime (fun p : Rows × List SurveyEntry => decidePlan p.1 p.2)
      (encPair F SurveyTags) Result := by
  let src := snd F SurveyTags
  let compile := square_poly.comp ((fst F SurveyTags).prod (menus_poly.comp src))
  let run := solve_squared_poly.comp compile
  let closed := (complete_poly.comp src).ite run (const none)
  exact (empty_menu_poly.comp src).ite (const (some false)) closed

theorem solve_board_poly : ComputableInPolyTime solveBoard Q Result :=
  decide_plan_poly.comp ((fst F (encPair Ns Js)).prod collect_poly)

attribute [local irreducible] close catalogue in
theorem normalized_board_poly : ComputableInPolyTime normalizedBoard F Q := by
  let table := ChainMatching.Resources.collisionTable_poly
  have count : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
    ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)
  let prepared := (table.prod count).prod catalogue_poly
  let live := close_poly.comp prepared
  exact table.prod (inventory_poly.prod live)

theorem solve_formula_poly : ComputableInPolyTime solveFormula F Result :=
  legal_poly.ite (solve_board_poly.comp normalized_board_poly) (const none)

#print axioms square_poly
#print axioms collect_poly
#print axioms solve_board_poly
#print axioms normalized_board_poly
#print axioms solve_formula_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe.Survey.Board
