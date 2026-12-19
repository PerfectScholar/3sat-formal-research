import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceProfiles

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := Cached.encPinOracle
private abbrev M := encPair L L
private abbrev P := encPair (encPair R L) (encPair M M)
private abbrev Ps := encList P
private abbrev Pos := encPair O (encPair F F)
private abbrev Ch := encPair B B
private abbrev Cs := encList Ch
private abbrev Z := encPair P M
private abbrev Zs := encList Z

private theorem action_poly :
    ComputableInPolyTime (fun p : Plan × Choice => action p.1 p.2) (encPair P Ch) M := by
  let q := fst P Ch
  let c := snd P Ch
  let slot := (q.prod (const (encOut := U) 0)).prod c.fst'
  exact Synthesis.slot_move_poly.comp (slot.prod c.snd')

attribute [local irreducible] Synthesis.localOK in
private theorem allowed_poly :
    ComputableInPolyTime (fun p : (Cached.Position × Plan) × Choice => allowed p.1.1 p.1.2 p.2)
      (encPair (encPair Pos P) Ch) B := by
  unfold allowed
  let p := fst (encPair Pos P) Ch
  let c := snd (encPair Pos P) Ch
  let slot := (p.snd'.prod (const (encOut := U) 0)).prod c.fst'
  exact Synthesis.slot_local_poly.comp ((p.fst'.prod slot).prod c.snd')

attribute [local irreducible] allowed in
private theorem local_choices_poly :
    ComputableInPolyTime (fun p : Cached.Position × Plan => localChoices p.1 p.2) (encPair Pos P) Cs :=
  filterWithInput (test := fun (p : Cached.Position × Plan) c => allowed p.1 p.2 c)
    (const choices) allowed_poly

private theorem rehost_poly :
    ComputableInPolyTime (fun p : Plan × Clause Nat => rehost p.1 p.2) (encPair P R) P := by
  let q := fst P R
  let w := snd P R
  let u := listGetDWithInput w (const (encOut := U) 0) (0,false)
  let v := listGetDWithInput w (const (encOut := U) 1) (0,false)
  let first := u.prod q.snd'.fst'.snd'
  let second := v.prod q.snd'.snd'.snd'
  exact q.fst'.prod (first.prod second)

attribute [local irreducible] rehost in
private theorem menu_poly :
    ComputableInPolyTime (fun p : Cached.Position × Plan => menu p.1 p.2) (encPair Pos P) Ps := by
  let p := fst (encPair Pos P) R
  let q := p.snd'
  let row := snd (encPair Pos P) R
  let bank := (fst Pos P).snd'.snd'
  let recipes := mapWithInput (f := fun (p : Cached.Position × Plan) r => rehost p.2 r)
    bank (rehost_poly.comp (q.prod row))
  exact cons' (snd Pos P) recipes

attribute [local irreducible] localChoices action in
private theorem probes_poly :
    ComputableInPolyTime (fun p : Cached.Position × List Plan => probes p.1 p.2) (encPair Pos Ps) Zs := by
  let A := encPair Pos Ps
  let B' := encPair A P
  let p := fst A P
  let q := snd A P
  let c := snd B' Ch
  let q' := (fst B' Ch).snd'
  let choices := local_choices_poly.comp (p.fst'.prod q)
  let one := mapWithInput (f := fun (p : (Cached.Position × List Plan) × Plan) c => (p.2,action p.2 c))
    choices (q'.prod (action_poly.comp (q'.prod c)))
  exact flatMapWithInput (f := fun (p : Cached.Position × List Plan) q =>
    (localChoices p.1 q).map fun c => (q,action q c)) (snd Pos Ps) one

private abbrev W := encPair (encPair O (encPair P P)) Ch
private abbrev WP := encPair W Z

attribute [local irreducible] action Reachable.checksPair in
private theorem keeps_probe_poly :
    ComputableInPolyTime (fun x : ((PinOracle × (Plan × Plan)) × Choice) × Probe =>
      keepsProbe x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2) WP B := by
  let p := fst W Z
  let z := snd W Z
  let o := p.fst'.fst'
  let old := p.fst'.snd'.fst'
  let new := p.fst'.snd'.snd'
  let c := p.snd'
  let other := z.fst'
  let m := z.snd'
  let a := action_poly.comp (old.prod c)
  let b := action_poly.comp (new.prod c)
  let same := beq old.fst'.fst' other.fst'.fst'
  let incomingOld := Reachable.checked_move_pair_poly.comp (((o.prod other).prod old).prod (m.prod a))
  let incomingNew := Reachable.checked_move_pair_poly.comp (((o.prod other).prod new).prod (m.prod b))
  let outboundOld := Reachable.checked_move_pair_poly.comp (((o.prod old).prod other).prod (a.prod m))
  let outboundNew := Reachable.checked_move_pair_poly.comp (((o.prod new).prod other).prod (b.prod m))
  exact bool_or' same (bool_and' (bool_or' (bool_not.comp outboundOld) outboundNew)
    (bool_or' (bool_not.comp incomingOld) incomingNew))

private abbrev Peers := encPair Pos Zs
private abbrev D := encPair Peers (encPair P P)

attribute [local irreducible] allowed localChoices keepsProbe in
theorem dominates_poly :
    ComputableInPolyTime (fun x : (Cached.Position × List Probe) × (Plan × Plan) =>
      dominates x.1.1 x.1.2 x.2.1 x.2.2) D B := by
  let E := encPair D Ch
  let a := fst D Ch
  let c := snd D Ch
  let old := a.snd'.fst'
  let new := a.snd'.snd'
  let p := a.fst'.fst'
  let tc := local_choices_poly.comp ((fst Peers (encPair P P)).fst'.prod (snd Peers (encPair P P)).fst')
  let eligible := allowed_poly.comp ((p.prod new).prod c)
  let x := fst E Z
  let z := snd E Z
  let probe := keeps_probe_poly.comp
    (((x.fst'.fst'.fst'.fst'.prod x.fst'.snd').prod x.snd').prod z)
  let all := allWithInput (test := fun (x : ((Cached.Position × List Probe) × (Plan × Plan)) × Choice) z =>
    keepsProbe x.1.1.1.1 x.1.2.1 x.1.2.2 x.2 z) a.fst'.snd' probe
  let tests := allWithInput (test := fun (x : (Cached.Position × List Probe) × (Plan × Plan)) c =>
    allowed x.1.1 x.2.2 c && x.1.2.all (keepsProbe x.1.1.1 x.2.1 x.2.2 c)) tc (bool_and' eligible all)
  let one := (snd Peers (encPair P P)).fst'.fst'
  let two := (snd Peers (encPair P P)).snd'.fst'
  exact bool_and' (bool_and' (beq one.fst' two.fst') (beq one.snd' two.snd')) tests

attribute [local irreducible] dominates in
private theorem winner_poly :
    ComputableInPolyTime (fun p : (Cached.Position × List Probe) × List Plan =>
      winner p.1.1 p.1.2 p.2) (encPair Peers Ps) (encOption P) := by
  let F' := encPair Peers Ps
  let A := encPair F' P
  let p := fst A P
  let old := snd A P
  let test := dominates_poly.comp (p.fst'.fst'.prod (old.prod p.snd'))
  let all := allWithInput (test := fun (p : ((Cached.Position × List Probe) × List Plan) × Plan) r =>
    dominates p.1.1.1 p.1.1.2 r p.2) (fst F' P).snd' test
  exact findWithInput (test := fun (p : (Cached.Position × List Probe) × List Plan) q =>
    p.2.all fun r => dominates p.1.1 p.1.2 r q) (snd Peers Ps) all

attribute [local irreducible] menu winner in
private theorem elect_one_poly :
    ComputableInPolyTime (fun x : (Cached.Position × List Probe) × Plan =>
      electOne x.1.1 x.1.2 x.2) (encPair Peers P) P := by
  let K := encPair Peers P
  let a := fst Peers P
  let seed := snd Peers P
  let bank := menu_poly.comp (a.fst'.prod seed)
  let run := winner_poly.comp (a.prod bank)
  refine (optionElimWithInput (body := fun (_ : (Cached.Position × List Probe) × Plan) q => q)
    run seed (snd K P)).of_enc_eq fun x => ?_
  apply congrArg P
  change electOne x.1.1 x.1.2 x.2 = (winner x.1.1 x.1.2 (menu x.1.1 x.2)).elim x.2 id
  unfold electOne
  cases winner x.1.1 x.1.2 (menu x.1.1 x.2) <;> rfl

attribute [local irreducible] probes menu electOne in
theorem elect_poly :
    ComputableInPolyTime (fun p : Cached.Position × List Plan => elect p.1 p.2) (encPair Pos Ps) Ps := by
  let Y := encPair Pos Ps
  let choices := snd Pos Ps
  let ctx := fst Pos Ps
  let make := menu_poly.comp ((fst Y P).fst'.prod (snd Y P))
  let catalog := flatMapWithInput (f := fun (p : Cached.Position × List Plan) q => menu p.1 q)
    choices make
  let peer := probes_poly.comp (ctx.prod catalog)
  let emit := mapWithInput (f := fun (p : (Cached.Position × List Probe) × List Plan) q =>
    electOne p.1.1 p.1.2 q) (snd Peers Ps) (elect_one_poly.comp ((fst (encPair Peers Ps) P).fst'.prod
      (snd (encPair Peers Ps) P)))
  exact emit.comp ((ctx.prod peer).prod choices)

#print axioms dominates_poly
#print axioms elect_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance
