import ResidualBorrowedCoverMandatoryRegionsSolver
import ResidualBorrowedCoverPairProjectionsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair R R
private abbrev J := encPair N E
private abbrev Js := encList J
private abbrev M := encPair J Y
private abbrev Ms := encList M
private abbrev Pin := encPair M B
private abbrev ModeEnc := encList Pin
private abbrev BlockEnc := encPair F (encPair Js Ms)
private abbrev Blocks := encList BlockEnc
private abbrev Board := Rows × List Block
private abbrev BoardEnc := encPair F Blocks
private abbrev Work := Board × Marks
private abbrev WorkEnc := encPair BoardEnc Ms
private abbrev data := encPair Ms Blocks
private abbrev Out := encOption (encOption Ns)

private theorem omissions_poly :
    ComputableInPolyTime (fun p : Block × Marks => omissions p.1 p.2) (encPair BlockEnc Ms) ModeEnc := by
  let stem := encPair BlockEnc Ms
  let fromBlock := (fst BlockEnc Ms).snd'.snd'
  let missing := bool_not.comp (contains (fst stem M).snd' (snd stem M))
  have kept := filterWithInput (test := fun (p : Block × Marks) m => !p.2.contains m) fromBlock missing
  exact (map ((id' (encIn := M)).prod (const (encOut := B) false))).comp kept

attribute [local irreducible] omissions restrictJobs in
private theorem restrict_block_poly :
    ComputableInPolyTime (fun p : Block × Marks => restrictBlock p.1 p.2) (encPair BlockEnc Ms) BlockEnc := by
  let b := fst BlockEnc Ms
  let allowed := restrict_jobs_poly.comp (b.snd'.fst'.prod omissions_poly)
  exact b.fst'.prod (allowed.prod b.snd'.snd')

private theorem forced_poly : ComputableInPolyTime forced BlockEnc Ms := by
  let inp := encPair BlockEnc M
  let pin := (snd BlockEnc M).prod (const (encOut := B) false)
  let mode := cons' pin (const ([] : Mode))
  let denied := bool_not.comp (feasible_poly.comp ((fst BlockEnc M).prod mode))
  exact filterWithInput (test := fun (b : Block) m => !feasible b [(m,false)])
    (snd F (encPair Js Ms)).snd' denied

attribute [local irreducible] restrictBlock forced in
private theorem flags_poly :
    ComputableInPolyTime (fun p : Block × Marks => flags p.1 p.2) (encPair BlockEnc Ms) Ms :=
  forced_poly.comp restrict_block_poly

attribute [local irreducible] flags in
theorem required_poly :
    ComputableInPolyTime (fun p : List Block × Marks => required p.1 p.2) (encPair Blocks Ms) Ms := by
  let inp := encPair Blocks Ms
  let args := (snd inp BlockEnc).prod (fst inp BlockEnc).snd'
  exact flatMapWithInput (f := fun (p : List Block × Marks) b => flags b p.2) (fst Blocks Ms)
    (flags_poly.comp args)

private theorem allowed_by_poly :
    ComputableInPolyTime (fun p : (Rows × Marks) × Mark => allowedBy p.1.1 p.1.2 p.2)
      (encPair (encPair F Ms) M) B := by
  let C := encPair F Ms
  let inp := encPair C M
  let root := fst inp M
  let a := (snd inp M).fst'
  let b := root.snd'.fst'
  let conflict := disagrees_poly.comp ((root.fst'.fst'.prod a).prod b)
  have blocked := anyWithInput (test := fun (p : (Rows × Marks) × Mark) (t : Mark) => disagrees p.1.1 t.1 p.2.1)
    (fst C M).snd' conflict
  exact bool_not.comp blocked

attribute [local irreducible] allowedBy required in
theorem push_poly :
    ComputableInPolyTime (fun p : Work => push p.1.1 p.1.2 p.2) WorkEnc Ms := by
  let current := encPair (encPair F Ms) Ms
  let req := required_poly.comp ((fst BoardEnc Ms).snd'.prod (snd BoardEnc Ms))
  let raw := ((fst BoardEnc Ms).fst'.prod req).prod (snd BoardEnc Ms)
  let found := allowed_by_poly.comp ((fst current M).fst'.prod (snd current M))
  let keep := filterWithInput (test := fun (p : (Rows × Marks) × Marks) m => allowedBy p.1.1 p.1.2 m)
    (snd (encPair F Ms) Ms) found
  exact keep.comp raw

private theorem iter_sublist (table : Rows) (bs : List Block) (ms : Marks) (n : Nat) :
    ((push table bs)^[n] ms).Sublist ms := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (push_sublist ..).trans ih

attribute [local irreducible] push in
theorem settle_poly :
    ComputableInPolyTime (fun p : Work => settle p.1.1 p.1.2 p.2) WorkEnc Ms := by
  let live := snd BoardEnc Ms
  exact iterateWith (par := Prod.fst) (step := fun (p : Board) m => push p.1 p.2 m)
    (fst BoardEnc Ms) ((length_list M).comp live) live push_poly live.polyBounded_length
    (fun p k _ => length_encList_sublist M (iter_sublist p.1.1 p.1.2 p.2 k))

private theorem possible_every_poly :
    ComputableInPolyTime (fun p : List Block × Marks => possibleEvery p.1 p.2) (encPair Blocks Ms) B := by
  let ctx := encPair Blocks Ms
  let b := snd ctx BlockEnc
  let live := (fst ctx BlockEnc).snd'
  let allowed := restrict_block_poly.comp (b.prod live)
  let check := feasible_poly.comp (allowed.prod (const ([] : Mode)))
  exact allWithInput (test := fun (p : List Block × Marks) b => feasible (restrictBlock b p.2) [])
    (fst Blocks Ms) check

private theorem model_part_poly :
    ComputableInPolyTime (fun p : List Nat × Block => trial p.2 p.1.contains) (encPair Ns BlockEnc) Js := by
  let T := encPair Ns BlockEnc
  let data := fst T M
  let m := snd T M
  let value := contains data.fst' (unary_to_binary.comp m.snd')
  let mode := mapWithInput (f := fun (p : List Nat × Block) m => (m,p.1.contains m.2))
    (snd Ns BlockEnc).snd'.snd' (m.prod value)
  exact maximum_poly.comp (restrict_jobs_poly.comp ((snd Ns BlockEnc).snd'.fst'.prod mode))

attribute [local irreducible] trial in
private theorem model_names_poly :
    ComputableInPolyTime (fun p : List Block × Marks => modelNames p.1 p.2) (encPair Blocks Ms) Ns := by
  let F := encPair Ns Blocks
  let ids := (map (unary_to_binary.comp (snd J Y))).comp (snd Blocks Ms)
  let args := (fst F BlockEnc).fst'.prod (snd F BlockEnc)
  have picked := flatMapWithInput (f := fun (p : List Nat × List Block) b => trial b p.1.contains)
    (snd Ns Blocks) (model_part_poly.comp args)
  exact ((map (fst N E)).comp picked).comp (ids.prod (fst Blocks Ms))

private abbrev Raw := Rows × (List Block × Marks)
private abbrev RawEnc := encPair F (encPair Blocks Ms)

attribute [local irreducible] required possibleEvery validate modelNames in
private theorem finish_poly :
    ComputableInPolyTime (fun p : Raw => finish p.1 p.2.1 p.2.2) RawEnc Out := by
  let base := snd F (encPair Blocks Ms)
  let read := model_names_poly.comp (base.fst'.prod (required_poly.comp base))
  let validated := validate_poly.comp ((fst F (encPair Blocks Ms)).prod read)
  exact (possible_every_poly.comp base).ite validated (const (some none))

attribute [local irreducible] finish settle prepared in
theorem solve_mandatory_poly : ComputableInPolyTime solveMandatory F Out := by
  let original := fst F data
  let build := snd F data
  let table := ChainMatching.Resources.collisionTable_poly.comp original
  let stage := table.prod build.snd'
  let live := settle_poly.comp (stage.prod build.fst')
  let args := original.prod (build.snd'.prod live)
  exact legal_poly.ite ((finish_poly.comp args).comp (id'.prod prepared_poly)) (const none)

#print axioms push_poly
#print axioms settle_poly
#print axioms solve_mandatory_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.PairProjection.Mandatory
