import ResidualBorrowedCoverSafeExposureWitness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup lookup_poly aliases_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev I := encPair J N
private abbrev Is := encList I
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Rep := encPair E B
private abbrev D := encPair Rep (encPair J J)
private abbrev Ds := encList D
private abbrev Req := encPair (encPair F Y) Js
private abbrev Ready := encPair (encPair Req Ds) Es
private abbrev Found := encOption I
private abbrev Out := encOption (encOption Js)
private abbrev Decode := encPair (encPair Es Is) Js
private abbrev Search := encPair (encPair Es Is) J

private theorem enumerate_poly : ComputableInPolyTime (fun js : List Job => js.zipIdx) Js Is := by
  let item := (fst J Y).prod (unary_to_binary.comp (snd J Y))
  apply ((map item).comp (zipIdx J)).of_enc_eq
  intro js
  simp only [Function.comp_apply,List.map_id_fun']
  rfl

attribute [local irreducible] lookup in
private theorem rename_poly :
    ComputableInPolyTime (fun p : Edges × Indexed => rename (lookup p.1) p.2) (encPair Es I) J := by
  let labels := fst Es I
  let x := snd Es I
  let tag := lookup_poly.comp (labels.prod x.snd')
  let key := cons' (tag.prod (const (encOut := B) true)) (const [])
  exact x.fst'.fst'.prod (x.fst'.snd'.fst'.prod key)

attribute [local irreducible] rename in
private theorem inverse_job_poly :
    ComputableInPolyTime (fun p : (Edges × List Indexed) × Job => inverseJob p.1.1 p.1.2 p.2) Search Found := by
  let root := fst Search I
  let i := snd Search I
  let renamed := rename_poly.comp (root.fst'.fst'.prod i)
  let selected := (beq renamed root.snd').ite ((optionSome I).comp i) (const none)
  exact findSome_poly (offer := fun (p : (Edges × List Indexed) × Job) i =>
    if rename (lookup p.1.1) i == p.2 then some i else none) (fst (encPair Es Is) J).snd' selected

private theorem to_list_poly : ComputableInPolyTime (Option.toList : Option Indexed → List Indexed) Found Is := by
  let out := optionElimWithInput (body := fun (_ : Option Indexed) i => [i])
    id' (const []) (cons' (snd Found I) (const []))
  exact out.of_enc_eq (fun v => by cases v <;> rfl)

attribute [local irreducible] inverseJob in
theorem inverse_jobs_poly :
    ComputableInPolyTime (fun p : (Edges × List Indexed) × List Job => inverseJobs p.1.1 p.1.2 p.2) Decode Is := by
  let root := fst Decode J
  let j := snd Decode J
  let check := to_list_poly.comp (inverse_job_poly.comp (root.fst'.prod j))
  let code := flatMapWithInput (f := fun (p : (Edges × List Indexed) × List Job) j =>
    (inverseJob p.1.1 p.1.2 j).toList) (snd (encPair Es Is) Js) check
  have exactList (ls : Edges) (entries : List Indexed) (jobs : List Job) :
      jobs.filterMap (inverseJob ls entries) = jobs.flatMap (fun j => (inverseJob ls entries j).toList) := by
    induction jobs with
    | nil => rfl
    | cons j jobs ih => cases picked : inverseJob ls entries j <;> simp [picked,ih]
  exact code.of_enc_eq (fun p => congrArg Is (exactList p.1.1 p.1.2 p.2))

attribute [local irreducible] maximum recolored acceptsConditional inverseJobs in
private theorem decide_placed_poly :
    ComputableInPolyTime (fun p : (Request × List Detail) × Edges => decidePlaced p.1.1 p.1.2 p.2) Ready Out := by
  let q := (fst (encPair Req Ds) Es).fst'
  let ls := snd (encPair Req Ds) Es
  let indexed := enumerate_poly.comp q.snd'
  let jobs := maximum_poly.comp (recolored_poly.comp (ls.prod indexed))
  let count := q.fst'.snd'
  let matched := beq ((length_list J).comp jobs) count
  let images := inverse_jobs_poly.comp ((ls.prod indexed).prod jobs)
  let exposed := (map (fst J N)).comp images
  let sat := (optionSome (encOption Js)).comp ((optionSome Js).comp exposed)
  exact accepts_conditional_poly.ite (matched.ite sat (const (some none))) (const none)

private theorem joined_poly : ComputableInPolyTime joined (encList Rep) Es :=
  (map (fst E B)).comp (filter (snd E B))

attribute [local irreducible] details joined decidePlaced in
theorem run_placed_poly : ComputableInPolyTime runPlaced Req Out := by
  let shared := id'.prod details_poly
  let items := (map (fst Rep (encPair J J))).comp (snd Req Ds)
  let labels := aliases_poly.comp (joined_poly.comp items)
  exact decide_placed_poly.comp ((id'.prod labels).comp shared)

attribute [local irreducible] strengthened runPlaced close in
private theorem finish_placed_poly : ComputableInPolyTime finishPlaced Req Out := by
  let c := (fst (encPair F Y) Js).snd'
  let jobs := snd (encPair F Y) Js
  let extra := strengthened_poly.prod c
  let remaining := close_poly.comp (extra.prod jobs)
  exact run_placed_poly.comp (extra.prod remaining)

attribute [local irreducible] runPlaced finishPlaced in
theorem learned_placed_poly : ComputableInPolyTime learnedPlaced Req Out := by
  let dispatch := optionElimWithInput (body := fun (_ : Request) r => some r)
    run_placed_poly finish_placed_poly ((optionSome (encOption Js)).comp (snd Req (encOption Js)))
  apply dispatch.of_enc_eq
  intro q
  unfold learnedPlaced
  cases runPlaced q <;> rfl

#print axioms inverse_jobs_poly
#print axioms run_placed_poly
#print axioms learned_placed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe
