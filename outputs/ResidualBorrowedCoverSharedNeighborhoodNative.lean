import ResidualBorrowedCoverSharedNeighborhoodSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 380000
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
private abbrev Counted := encPair Y Ts
private abbrev Input := (Rows × Nat) × List Job
private abbrev EncIn := encPair (encPair F Y) Js
private abbrev Out := encOption (encOption Ns)

theorem neighbors_poly :
    ComputableInPolyTime (fun p : (Rows × List Job) × Job => neighbors p.1.1 p.1.2 p.2)
      (encPair C J) Js := by
  let D := encPair C J
  let src := fst D J
  let c := src.fst'.fst'
  let a := src.snd'
  let b := snd D J
  let check := disagrees_poly.comp ((c.prod a).prod b)
  exact filterWithInput (test := fun (p : (Rows × List Job) × Job) (j : Job) => disagrees p.1.1 p.2 j)
    (fst C J).snd' check

attribute [local irreducible] neighbors in
theorem notes_poly :
    ComputableInPolyTime (fun p : Rows × List Job => notes p.1 p.2) C Ts :=
  mapWithInput (f := fun (p : Rows × List Job) (j : Job) => (j,neighbors p.1 p.2 j))
    (snd F Js) ((snd C J).prod neighbors_poly)

private theorem profiles_poly : ComputableInPolyTime profiles Ts Ps :=
  (AutarkyProfile.dedup_poly Js).comp
    ((filter (bool_not.comp (listIsEmpty' J))).comp (map (snd J Js)))

private theorem avoid_poly :
    ComputableInPolyTime (fun p : Notes × Profile => avoid p.1 p.2) (encPair Ts Js) Js := by
  let H := encPair Ts Js
  let name := (fst H T).snd'
  let stored := (snd H T).snd'
  let ok := bool_not.comp (beq stored name)
  have retained := filterWithInput (test := fun (p : Notes × Profile) (n : Job × Profile) => n.2 != p.2)
    (fst Ts Js) ok
  exact (map (fst J Js)).comp retained

private theorem reaches_poly :
    ComputableInPolyTime (fun p : Nat × List Job => reaches p.1 p.2) (encPair Y Js) B := by
  let size := (length_list J).comp (maximum_poly.comp (snd Y Js))
  exact beq size (fst Y Js)

private theorem unavoidable_poly :
    ComputableInPolyTime (fun p : (Nat × Notes) × Profile => unavoidable p.1.1 p.1.2 p.2)
      (encPair Counted Js) B := by
  let ctx := fst Counted Js
  let filtered := avoid_poly.comp (ctx.snd'.prod (snd Counted Js))
  exact bool_not.comp (reaches_poly.comp (ctx.fst'.prod filtered))

attribute [local irreducible] profiles unavoidable in
private theorem forbidden_poly :
    ComputableInPolyTime (fun p : Nat × Notes => forbidden p.1 p.2) Counted Js := by
  let todo := profiles_poly.comp (snd Y Ts)
  let prohibited := filterWithInput (test := fun (p : Nat × Notes) q => unavoidable p.1 p.2 q)
    todo unavoidable_poly
  exact (flatten J).comp prohibited

attribute [local irreducible] notes forbidden in
theorem push_poly :
    ComputableInPolyTime (fun p : Input => push p.1.1 p.1.2 p.2) EncIn Js := by
  let group := fst (encPair F Y) Js
  let live := snd (encPair F Y) Js
  let catalog := notes_poly.comp (group.fst'.prod live)
  let denied := forbidden_poly.comp (group.snd'.prod catalog)
  let data := encPair Js Js
  let remove := bool_not.comp (contains (fst data J).snd' (snd data J))
  let step := filterWithInput (test := fun (p : List Job × List Job) j => !p.2.contains j)
    (fst Js Js) remove
  exact step.comp (live.prod denied)

attribute [local irreducible] push in
theorem settle_poly :
    ComputableInPolyTime (fun p : Input => settle p.1.1 p.1.2 p.2) EncIn Js := by
  let live := snd (encPair F Y) Js
  exact iterateWith (par := Prod.fst) (step := fun (p : Rows × Nat) a => push p.1 p.2 a)
    (fst (encPair F Y) Js) ((length_list J).comp live) live push_poly live.polyBounded_length
    (fun p k _ => length_encList_sublist J (iterate_sublist p.1.1 p.1.2 p.2 k))

private theorem quiet_poly :
    ComputableInPolyTime (fun p : Rows × List Job => quiet p.1 p.2) C Js :=
  filterWithInput (test := fun (p : Rows × List Job) j => (neighbors p.1 p.2 j).isEmpty)
    (snd F Js) ((listIsEmpty' J).comp neighbors_poly)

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

attribute [local irreducible] fromSettled settle catalogue in
theorem solve_shared_poly : ComputableInPolyTime solveShared F Out := by
  let base := ChainMatching.Resources.collisionTable_poly.prod count_poly
  let saved := fst (encPair F Y) Js
  let prepare := base.prod catalogue_poly
  let launch := saved.prod settle_poly
  exact legal_poly.ite (from_settled_poly.comp (launch.comp prepare)) (const none)

#print axioms notes_poly
#print axioms push_poly
#print axioms settle_poly
#print axioms solve_shared_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood
