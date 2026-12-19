import ResidualBorrowedCoverNeighborhoodCutSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev E := encPair R R
private abbrev J := encPair N E
private abbrev Js := encList J
private abbrev Ps := encList Js
private abbrev T := encPair J Js
private abbrev Ts := encList T
private abbrev Ns := encList N
private abbrev C := encPair F Js
private abbrev Counted := encPair (encPair Y Js) Ts
private abbrev Input := (Rows × Nat) × List Job
private abbrev EncIn := encPair (encPair F Y) Js
private abbrev Out := encOption (encOption Ns)

private theorem profiles_poly : ComputableInPolyTime profiles Ts Ps :=
  (AutarkyProfile.dedup_poly Js).comp
    ((filter (bool_not.comp (listIsEmpty' J))).comp (map (snd J Js)))

private theorem reaches_poly :
    ComputableInPolyTime (fun p : Nat × List Job => reaches p.1 p.2) (encPair Y Js) B := by
  let size := (length_list J).comp (maximum_poly.comp (snd Y Js))
  exact beq size (fst Y Js)

private theorem outside_poly :
    ComputableInPolyTime (fun p : List Job × Profile => outside p.1 p.2) (encPair Js Js) Js := by
  let context := encPair Js Js
  let allowed := bool_not.comp (contains (fst context J).snd' (snd context J))
  exact filterWithInput (test := fun (p : List Job × Profile) (j : Job) => !p.2.contains j)
    (fst Js Js) allowed

attribute [local irreducible] profiles outside reaches in
theorem missing_poly :
    ComputableInPolyTime (fun p : (Nat × List Job) × Notes => missing p.1.1 p.1.2 p.2) Counted Ps := by
  let base := fst Counted Js
  let data := base.fst'
  let profile := snd Counted Js
  let retained := outside_poly.comp (data.snd'.prod profile)
  let reject := bool_not.comp (reaches_poly.comp (data.fst'.prod retained))
  exact filterWithInput
    (test := fun (p : (Nat × List Job) × Notes) q => !reaches p.1.1 (outside p.1.2 q))
    (profiles_poly.comp (snd (encPair Y Js) Ts)) reject

attribute [local irreducible] notes missing in
theorem cut_poly : ComputableInPolyTime (fun p : Input => cut p.1.1 p.1.2 p.2) EncIn Js := by
  let controls := fst (encPair F Y) Js
  let live := snd (encPair F Y) Js
  let catalog := SharedNeighborhood.notes_poly.comp (controls.fst'.prod live)
  let marked := missing_poly
  let name := (snd (encPair Ts Ps) T).snd'
  let denied := (fst (encPair Ts Ps) T).snd'
  let ok := bool_not.comp (contains denied name)
  let retained := filterWithInput (test := fun (p : Notes × List Profile) (item : Job × Profile) =>
    !p.2.contains item.2) (fst Ts Ps) ok
  let read := (map (fst J Js)).comp retained
  exact (read.comp ((snd (encPair Y Js) Ts).prod marked)).comp ((controls.snd'.prod live).prod catalog)

attribute [local irreducible] cut in
theorem close_poly :
    ComputableInPolyTime (fun p : Input => close p.1.1 p.1.2 p.2) EncIn Js := by
  let live := snd (encPair F Y) Js
  exact iterateWith (par := Prod.fst) (step := fun (p : Rows × Nat) a => cut p.1 p.2 a)
    (fst (encPair F Y) Js) ((length_list J).comp live) live cut_poly live.polyBounded_length
    (fun p k _ => length_encList_sublist J (iterate_cut_sublist p.1.1 p.1.2 p.2 k))

private theorem quiet_poly :
    ComputableInPolyTime (fun p : Rows × List Job => quiet p.1 p.2) C Js :=
  filterWithInput (test := fun (p : Rows × List Job) j => (neighbors p.1 p.2 j).isEmpty)
    (snd F Js) ((listIsEmpty' J).comp SharedNeighborhood.neighbors_poly)

attribute [local irreducible] quiet maximum reaches in
private theorem from_settled_poly :
    ComputableInPolyTime (fun p : Input => fromSettled p.1.1 p.1.2 p.2) EncIn Out := by
  let params := fst (encPair F Y) Js
  let live := snd (encPair F Y) Js
  let picked := maximum_poly.comp (quiet_poly.comp (params.fst'.prod live))
  let saved := encPair (encPair Y Js) Js
  let record := (params.snd'.prod live).prod picked
  let data := fst (encPair Y Js) Js
  let answer := snd (encPair Y Js) Js
  let size := (length_list J).comp answer
  let names := (map (fst N E)).comp answer
  let sat := (optionSome (encOption Ns)).comp ((optionSome Ns).comp names)
  let undecided := (reaches_poly.comp data).ite
    (const (encIn := saved) (encOut := Out) none) (const (encIn := saved) (encOut := Out) (some none))
  exact ((beq size data.fst').ite sat undecided).comp record

private theorem count_poly :
    ComputableInPolyTime (fun f : Rows => (domains f).length) F Y := by
  exact (((length_list N).comp inventory_poly)).of_enc_eq (by intro f; simp)

attribute [local irreducible] fromSettled close catalogue in
theorem solve_cut_poly : ComputableInPolyTime solveCut F Out := by
  let table := ChainMatching.Resources.collisionTable_poly.prod count_poly
  let parameters := fst (encPair F Y) Js
  let prepared := table.prod catalogue_poly
  let work := parameters.prod close_poly
  exact legal_poly.ite (from_settled_poly.comp (work.comp prepared)) (const none)

#print axioms missing_poly
#print axioms cut_poly
#print axioms close_poly
#print axioms solve_cut_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut
