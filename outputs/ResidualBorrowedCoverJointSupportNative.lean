import ResidualBorrowedCoverJointSupportSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup lookup_poly aliases_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Points := encPair R R
private abbrev J := encPair N Points
private abbrev Js := encList J
private abbrev I := encPair J N
private abbrev Is := encList I
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair I I
private abbrev Ps := encList P
private abbrev Reply := encPair E B
private abbrev Replies := encList Reply
private abbrev Ns := encList N
private abbrev C := encPair F Y
private abbrev RequestEnc := encPair C Js
private abbrev D := encPair Reply (encPair J J)
private abbrev Ds := encList D
private abbrev Extra := encPair RequestEnc Ds
private abbrev Ready := encPair Extra Es
private abbrev VerdictEnc := encOption (encOption Ns)

private theorem enumerate_poly : ComputableInPolyTime (fun js : List Job => js.zipIdx) Js Is := by
  let item := (fst J Y).prod (unary_to_binary.comp (snd J Y))
  apply ((map item).comp (zipIdx J)).of_enc_eq
  intro js
  simp only [Function.comp_apply, List.map_id_fun']
  rfl

private theorem pin_poly :
    ComputableInPolyTime (fun p : List Job × Pins => pin p.1 p.2) (encPair Js (encPair Points Points)) Js := by
  let A := encPair Js (encPair Points Points)
  let pins := (fst A J).snd'
  let j := (snd A J).snd'
  let first := bool_or' (bne j.fst' pins.fst'.fst') (beq j.snd' pins.fst'.snd')
  let second := bool_or' (bne j.fst' pins.snd'.fst') (beq j.snd' pins.snd'.snd')
  exact filterWithInput (test := fun (p : List Job × Pins) (job : Job) => honors p.2.1 job && honors p.2.2 job)
    (fst Js (encPair Points Points)) (bool_and' first second)

private theorem support_poly :
    ComputableInPolyTime (fun p : (Nat × List Job) × Pins => coSupports p.1.1 p.1.2 p.2)
      (encPair (encPair Y Js) (encPair Points Points)) B := by
  let args := fst (encPair Y Js) (encPair Points Points)
  let pinned := pin_poly.comp (args.snd'.prod (snd (encPair Y Js) (encPair Points Points)))
  exact beq ((length_list J).comp (maximum_poly.comp pinned)) args.fst'

private theorem trimmed_poly :
    ComputableInPolyTime (fun p : Request × (Job × Job) => trimmed p.1.1.1 p.1.2 p.2.1 p.2.2)
      (encPair RequestEnc (encPair J J)) Js := by
  let context := encPair RequestEnc (encPair J J)
  let root := (fst context J).fst'
  let a := (fst context J).snd'.fst'
  let b := (fst context J).snd'.snd'
  let j := snd context J
  let denyA := disagrees_poly.comp ((root.fst'.fst'.prod a).prod j)
  let denyB := disagrees_poly.comp ((root.fst'.fst'.prod b).prod j)
  exact filterWithInput (test := fun (p : Request × (Job × Job)) (j : Job) =>
    !disagrees p.1.1.1 p.2.1 j && !disagrees p.1.1.1 p.2.2 j)
    (fst RequestEnc (encPair J J)).snd' (bool_and' (bool_not.comp denyA) (bool_not.comp denyB))

attribute [local irreducible] trimmed coSupports in
theorem joint_support_poly :
    ComputableInPolyTime
      (fun p : Request × (Job × Job) => jointlySupports p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair RequestEnc (encPair J J)) B := by
  let count := (fst RequestEnc (encPair J J)).fst'.snd'
  let jobs := snd RequestEnc (encPair J J)
  let pinKeys := jobs.fst'.snd'.prod jobs.snd'.snd'
  exact support_poly.comp ((count.prod trimmed_poly).prod pinKeys)

attribute [local irreducible] classify in
private theorem describe_poly :
    ComputableInPolyTime (fun p : Request × Pair => describe p.1 p.2)
      (encPair RequestEnc P) (encOption D) := by
  let args := (fst (encPair RequestEnc P) Reply).snd'
  let jobs := args.fst'.fst'.prod args.snd'.fst'
  exact optionMapWithInput (f := fun (p : Request × Pair) (r : Record) => (r,(p.2.1.1,p.2.2.1)))
    classify_poly ((snd (encPair RequestEnc P) Reply).prod jobs)

private theorem option_list_poly : ComputableInPolyTime (Option.toList : Option Detail → List Detail)
    (encOption D) Ds := by
  let code := optionElimWithInput (body := fun (_ : Option Detail) x => [x])
    (id' (encIn := encOption D)) (const []) (cons' (snd (encOption D) D) (const []))
  exact code.of_enc_eq (fun x => by cases x <;> rfl)

attribute [local irreducible] pairs describe in
theorem details_poly : ComputableInPolyTime details RequestEnc Ds := by
  let candidates := pairs_poly.comp (enumerate_poly.comp (snd C Js))
  let code := flatMapWithInput (f := fun (q : Request) (p : Pair) => (describe q p).toList)
    candidates (option_list_poly.comp describe_poly)
  have same (q : Request) (xs : List Pair) :
      xs.flatMap (fun p => (describe q p).toList) = xs.filterMap (describe q) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases option : describe q x <;> simp [option,ih]
  exact code.of_enc_eq (fun q => congrArg Ds (same q _).symm)

attribute [local irreducible] jointlySupports lookup in
private theorem detail_check_poly :
    ComputableInPolyTime (fun p : (Request × Edges) × Detail => passDetail p.1.1 p.1.2 p.2)
      (encPair (encPair RequestEnc Es) D) B := by
  let ctx := fst (encPair RequestEnc Es) D
  let row := snd (encPair RequestEnc Es) D
  let a := lookup_poly.comp (ctx.snd'.prod row.fst'.fst'.fst')
  let b := lookup_poly.comp (ctx.snd'.prod row.fst'.fst'.snd')
  let quick := bool_or' row.fst'.snd' (bne a b)
  exact quick.ite (const true) (bool_not.comp (joint_support_poly.comp (ctx.fst'.prod row.snd')))

attribute [local irreducible] passDetail in
theorem accepts_poly :
    ComputableInPolyTime (fun p : (Request × List Detail) × Edges => accepts p.1.1 p.2 p.1.2)
      Ready B := by
  let outer := fst Ready D
  let data := (outer.fst'.fst'.prod outer.snd').prod (snd Ready D)
  exact allWithInput (test := fun (p : (Request × List Detail) × Edges) (d : Detail) =>
    passDetail p.1.1 p.2 d) (fst Extra Es).snd' (detail_check_poly.comp data)

attribute [local irreducible] accepts recolored maximum in
private theorem decide_joint_poly :
    ComputableInPolyTime (fun p : (Request × List Detail) × Edges => decideJoint p.1.1 p.1.2 p.2)
      Ready VerdictEnc := by
  let q := (fst Extra Es).fst'
  let labels := snd Extra Es
  let indexed := enumerate_poly.comp q.snd'
  let picked := maximum_poly.comp (recolored_poly.comp (labels.prod indexed))
  let saved := q.fst'.snd'.prod picked
  let selected := snd Y Js
  let name := map (fst N Points)
  let sat := (optionSome (encOption Ns)).comp ((optionSome Ns).comp (name.comp selected))
  let enough := beq ((length_list J).comp selected) (fst Y Js)
  exact accepts_poly.ite ((enough.ite sat (const (some none))).comp saved) (const none)

private theorem joined_poly : ComputableInPolyTime joined Replies Es :=
  (map (fst E B)).comp (filter (snd E B))

attribute [local irreducible] details joined decideJoint in
theorem run_joint_poly : ComputableInPolyTime runJoint RequestEnc VerdictEnc := by
  let saved := (id' (encIn := RequestEnc)).prod details_poly
  let records := (map (fst Reply (encPair J J))).comp (snd RequestEnc Ds)
  let labels := aliases_poly.comp (joined_poly.comp records)
  exact decide_joint_poly.comp (((id' (encIn := Extra)).prod labels).comp saved)

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runJoint close catalogue in
theorem solve_joint_poly : ComputableInPolyTime solveJoint F VerdictEnc := by
  let args := ChainMatching.Resources.collisionTable_poly.prod count_poly
  let prepared := args.prod catalogue_poly
  let runOn := run_joint_poly.comp ((fst C Js).prod close_poly)
  exact legal_poly.ite (runOn.comp prepared) (const none)

#print axioms joint_support_poly
#print axioms details_poly
#print axioms accepts_poly
#print axioms run_joint_poly
#print axioms solve_joint_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport
