import ResidualCyclicWindowAffineDirectedCapacityBranch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)

set_option maxRecDepth 17800
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := AffineRows.encEqn
private abbrev S := encPair G F
private abbrev Q := encPair S R
private abbrev O := GuardImplicationTable.encOracle
private abbrev Out := encOption B

private theorem pinned_poly : ComputableInPolyTime (fun p : State × Clause Nat => pinned p.1 p.2) Q G :=
  listAppend' (AffineClauseVolume.deny_poly.comp (snd S R)) (fst S R).fst'

attribute [local irreducible] pinned AffineAbsorption.hidden in
private theorem hidden_poly : ComputableInPolyTime (fun p : State × Clause Nat => hidden p.1 p.2) Q (encList N) := by
  let s := fst S R
  have privateNames := AffineAbsorption.hidden_poly.comp
    ((pinned_poly.prod s.snd').prod (const (encOut := encList N) []))
  have fixedNames := (map (fst N B)).comp (snd S R)
  exact listAppend' fixedNames privateNames

attribute [local irreducible] pinned hidden AffineRows.project GuardedPrivateEnvelope.assume in
theorem condition_poly : ComputableInPolyTime (fun p : State × Clause Nat => condition p.1 p.2) Q S :=
  (AffineRows.project_poly.comp (pinned_poly.prod hidden_poly)).prod
    (GuardedPrivateEnvelope.assume_poly.comp ((fst S R).snd'.prod (snd S R)))

private theorem exclusive_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × AffineEquation Nat => exclusive p.1 p.2) (encPair O E) B := by
  let P := encPair O E
  let input := fst P N
  let sub := fst (encPair P N) N
  let y := snd (encPair P N) N
  let pair := (sub.snd'.prod (const (encOut := B) true)).prod (y.prod (const (encOut := B) false))
  let precedes := GuardImplicationTable.precedes_poly.comp (sub.fst'.fst'.prod pair)
  let test := bool_or' (beq sub.snd' y) precedes
  let scan := allWithInput
    (test := fun (q : (GuardImplicationTable.Oracle × AffineEquation Nat) × Nat) v =>
      q.2 == v || GuardImplicationTable.precedes q.1.1 (q.2,true) (v,false))
    (encAffineEquation_vars_polyTime N input.snd') test
  exact allWithInput
    (test := fun (p : GuardImplicationTable.Oracle × AffineEquation Nat) x =>
      p.2.vars.all fun y => x == y || GuardImplicationTable.precedes p.1 (x,true) (y,false))
    (encAffineEquation_vars_polyTime N (snd O E)) scan

attribute [local irreducible] exclusive GuardImplicationTable.build in
theorem ready_poly : ComputableInPolyTime ready S B := by
  let q := encPair O G
  let o := (fst q E).fst'
  let e := snd q E
  let empty := (listIsEmpty' N).comp (encAffineEquation_vars_polyTime N e)
  let check := bool_or' empty (bool_and' (encAffineEquation_rhs_polyTime N e)
    (exclusive_poly.comp (o.prod e)))
  let scan := allWithInput (test := fun (p : GuardImplicationTable.Oracle × XORSAT.System) e =>
    e.vars.isEmpty || (e.rhs && exclusive p.1 e)) (snd O G) check
  exact scan.comp ((GuardImplicationTable.build_poly.comp (snd G F)).prod (fst G F))

private theorem relaxed_poly : ComputableInPolyTime relaxed S F :=
  listAppend' (snd G F) (AffineHallDemands.demands_poly.comp (fst G F))

attribute [local irreducible] relaxed ready WidePairSupport.Capacity.inspect in
theorem decide_on_poly : ComputableInPolyTime decideOn S Out := by
  let hit := WidePairSupport.Capacity.inspect_poly.comp relaxed_poly
  let accept := ready_poly.ite (const (encOut := Out) (some true)) (const (encOut := Out) none)
  let body := (snd S B).ite (accept.comp (fst S B)) (const (encOut := Out) (some false))
  let branch := optionElimWithInput (body := fun (q : State) b =>
    if b then (if ready q then some true else none) else some false)
    hit (const (encOut := Out) none) body
  refine branch.of_enc_eq fun q => ?_
  cases h : WidePairSupport.Capacity.inspect (relaxed q) with
  | none => simp [decideOn,h]
  | some b =>
    cases b <;> simp [decideOn,h]

attribute [local irreducible] decideOn condition in
theorem decide_denied_poly : ComputableInPolyTime (fun p : State × Clause Nat => decideDenied p.1 p.2) Q Out :=
  decide_on_poly.comp condition_poly

#print axioms condition_poly
#print axioms ready_poly
#print axioms decide_denied_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch
