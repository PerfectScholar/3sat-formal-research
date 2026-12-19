import ResidualBorrowedCoverMixedModes

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
  (compatible compatible_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 980000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Ns := encList N
private abbrev Pick := encOption Js
private abbrev M := encPair Pick Pick
private abbrev E := encPair N (encOption M)
private abbrev Plan := encList E
private abbrev O := encOracle
private abbrev NR := encPair N R
private abbrev Records := encList NR
private abbrev T := encPair F Plan
private abbrev OC := encPair O R
private abbrev Work := encPair (encPair Plan F) (encPair O Js)

private theorem use_mode_poly :
    ComputableInPolyTime (fun p : Modes × Bool => useMode p.1 p.2) (encPair M B) Pick :=
  (snd M B).ite (fst M B).snd' (fst M B).fst'

attribute [local irreducible] useMode in
private theorem read_option_poly :
    ComputableInPolyTime (fun p : Entry × Bool => readOption p.1 p.2) (encPair E B) Pick := by
  let input := encPair E B
  let body := use_mode_poly.comp ((snd input M).prod (fst input M).snd')
  let out := optionElimWithInput (body := fun (p : Entry × Bool) m => useMode m p.2)
    (fst E B).snd' (const none) body
  apply out.of_enc_eq
  intro p
  change Pick (p.1.2.bind fun m => useMode m p.2) =
    Pick (Option.elim p.1.2 none fun m => useMode m p.2)
  cases p.1.2 <;> rfl

private theorem clash_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × Nat) => clash p.1 p.2.1 p.2.2)
      (encPair F (encPair N N)) B := by
  let table := fst F (encPair N N)
  let names := snd F (encPair N N)
  let a := names.fst'.prod (const (encOut := B) false)
  let b := names.snd'.prod (const (encOut := B) false)
  exact bool_or' (contains table (cons' a (cons' b (const [])))) (contains table (cons' b (cons' a (const []))))

attribute [local irreducible] clash readOption in
private theorem name_units_poly :
    ComputableInPolyTime (fun p : (Rows × Nat) × Entry => nameUnits p.1.1 p.1.2 p.2)
      (encPair (encPair F N) E) R := by
  let input := encPair (encPair F N) E
  let step := encPair input B
  let ctx := fst input B
  let e := ctx.snd'
  let b := snd input B
  let read := optionGetDWithInput (read_option_poly.comp (e.prod b)) (const [])
  let data := (fst step J).fst'.fst'
  let j := snd step J
  let blocked := clash_poly.comp (data.fst'.prod (data.snd'.prod j.fst'))
  let denies := anyWithInput (test := fun (p : ((Rows × Nat) × Entry) × Bool) (j : Job) =>
    clash p.1.1.1 p.1.1.2 j.1) read blocked
  let bits := filterWithInput (test := fun (p : (Rows × Nat) × Entry) (b : Bool) =>
    ((readOption p.2 b).getD []).any fun j => clash p.1.1 p.1.2 j.1) (const [false,true]) denies
  exact mapWithInput (f := fun (p : (Rows × Nat) × Entry) (b : Bool) => (p.2.1,!b))
    bits (e.fst'.prod (bool_not.comp b))

attribute [local irreducible] nameUnits in
theorem name_mask_poly :
    ComputableInPolyTime (fun p : (Rows × List Entry) × Nat => nameMask p.1.1 p.1.2 p.2)
      (encPair T N) R := by
  let ctx := fst (encPair T N) E
  let e := snd (encPair T N) E
  let slot := ((ctx.fst'.fst'.prod ctx.snd').prod e)
  exact flatMapWithInput (f := fun (p : (Rows × List Entry) × Nat) e => nameUnits p.1.1 p.2 e)
    (fst T N).snd' (name_units_poly.comp slot)

attribute [local irreducible] nameMask in
private theorem name_records_poly :
    ComputableInPolyTime (fun p : (Rows × List Entry) × List Job => nameRecords p.1.1 p.1.2 p.2)
      (encPair T Js) Records := by
  let root := encPair T Js
  let names := (AutarkyProfile.dedup_poly N).comp ((map (fst N (encPair R R))).comp (snd T Js))
  let n := snd root N
  let masked := name_mask_poly.comp ((fst root N).fst'.prod n)
  exact mapWithInput (f := fun (p : (Rows × List Entry) × List Job) n => (n,nameMask p.1.1 p.1.2 n))
    names (n.prod masked)

attribute [local irreducible] compatible in
theorem mask_check_poly :
    ComputableInPolyTime (fun p : Oracle × Clause' => maskCheck p.1 p.2) OC B := by
  let args := encPair OC L
  let root := fst args L
  let fixed := root.fst'.fst'
  let left := root.snd'
  let right := snd args L
  let edge := compatible_poly.comp (fixed.prod (left.prod right))
  let inner := allWithInput (test := fun (p : (Oracle × Clause') × Literal Nat) r =>
    compatible p.1.1 p.2 r) (fst OC L).snd' edge
  let all := allWithInput (test := fun (p : Oracle × Clause') l => p.2.all (compatible p.1 l))
    (snd O R) inner
  exact bool_and' (bool_not.comp (fst O R).fst') all

private theorem viable_records_poly :
    ComputableInPolyTime (fun p : Oracle × List NameRecord => viableRecords p.1 p.2) (encPair O Records) Records := by
  let data := (fst (encPair O Records) NR).fst'
  let r := snd (encPair O Records) NR
  exact filterWithInput (test := fun (p : Oracle × List NameRecord) (r : NameRecord) => maskCheck p.1 r.2)
    (snd O Records) (mask_check_poly.comp (data.prod r.snd'))

private theorem pair_bans_poly :
    ComputableInPolyTime (fun p : Oracle × List NameRecord => pairBans p.1 p.2) (encPair O Records) F := by
  let root := encPair O Records
  let args := encPair root NR
  let data := fst args NR
  let u := data.snd'
  let v := snd args NR
  let both := listAppend' u.snd' v.snd'
  let ask := mask_check_poly.comp (data.fst'.fst'.prod both)
  let rejected := filterWithInput
    (test := fun (p : (Oracle × List NameRecord) × NameRecord) (v : NameRecord) =>
      !maskCheck p.1.1 (p.2.2 ++ v.2)) (fst root NR).snd' (bool_not.comp ask)
  let head := u.fst'.prod (const (encOut := B) false)
  let tail := v.fst'.prod (const (encOut := B) false)
  let bans := mapWithInput (f := fun (p : (Oracle × List NameRecord) × NameRecord) (v : NameRecord) =>
    [(p.2.1,false),(v.1,false)]) rejected (cons' head (cons' tail (const [])))
  exact flatMapWithInput (f := fun (p : Oracle × List NameRecord) (u : NameRecord) =>
    (p.2.filter fun v => !maskCheck p.1 (u.2 ++ v.2)).map fun v => [(u.1,false),(v.1,false)])
    (snd O Records) bans

private theorem restrict_outside_poly :
    ComputableInPolyTime (fun p : List NameRecord × List Job => restrictOutside p.1 p.2)
      (encPair Records Js) Js := by
  let roots := (fst (encPair Records Js) J).fst'
  let names := (map (fst N R)).comp roots
  let j := snd (encPair Records Js) J
  exact filterWithInput (test := fun (p : List NameRecord × List Job) j => (p.1.map Prod.fst).contains j.1)
    (snd Records Js) (contains names j.fst')

attribute [local irreducible] viableRecords nameRecords pairBans restrictOutside in
theorem interface_for_poly :
    ComputableInPolyTime (fun p : (List Entry × Rows) × (Oracle × List Job) =>
      interfaceFor p.1.1 p.1.2 p.2.1 p.2.2) Work (encPair F Js) := by
  let first := fst (encPair Plan F) (encPair O Js)
  let last := snd (encPair Plan F) (encPair O Js)
  let catalog := name_records_poly.comp ((first.snd'.prod first.fst').prod last.snd')
  let viable := viable_records_poly.comp (last.fst'.prod catalog)
  let bans := pair_bans_poly.comp (last.fst'.prod viable)
  let kept := restrict_outside_poly.comp (viable.prod last.snd')
  exact (listAppend' first.snd' bans).prod kept

#print axioms name_mask_poly
#print axioms mask_check_poly
#print axioms interface_for_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed
