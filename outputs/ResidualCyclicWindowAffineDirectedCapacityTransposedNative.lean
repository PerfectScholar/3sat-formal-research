import ResidualCyclicWindowAffineDirectedCapacityTransposed

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev S := encPair G F
private abbrev O := GuardImplicationTable.encOracle
private abbrev T := encPair L (encPair L L)
private abbrev M := encPair T (encPair T T)
private abbrev Ts := encList T
private abbrev Ms := encList M
private abbrev J := encPair T U
private abbrev Js := encList J

private theorem render_poly : ComputableInPolyTime render T R := by
  let p := id' (encIn := T)
  exact cons' p.fst' (cons' p.snd'.fst' (cons' p.snd'.snd' (const [])))

private theorem pack_poly : ComputableInPolyTime pack R T := by
  let p := id' (encIn := R)
  let read (i : Nat) := listGetDWithInput p (const (encOut := U) i) defaults
  exact (read 0).prod ((read 1).prod (read 2))

attribute [local irreducible] Signed.recover pack in
theorem rows_poly : ComputableInPolyTime rows S Ts := by
  let small := beq (length_list L) (const (encOut := U) 3)
  exact ((map pack_poly).comp (filter small)).comp Signed.recover_poly

private theorem permutations_poly : ComputableInPolyTime permutations T Ts := by
  let p := id' (encIn := T)
  let a := p.fst'
  let b := p.snd'.fst'
  let c := p.snd'.snd'
  exact cons' (a.prod (b.prod c)) (cons' (a.prod (c.prod b))
    (cons' (b.prod (a.prod c)) (cons' (b.prod (c.prod a))
      (cons' (c.prod (a.prod b)) (cons' (c.prod (b.prod a)) (const []))))))

private theorem transpose_poly : ComputableInPolyTime transpose M M := by
  let p := id' (encIn := M)
  let a := p.fst'
  let b := p.snd'.fst'
  let c := p.snd'.snd'
  exact (a.fst'.prod (b.fst'.prod c.fst')).prod
    ((a.snd'.fst'.prod (b.snd'.fst'.prod c.snd'.fst')).prod
      (a.snd'.snd'.prod (b.snd'.snd'.prod c.snd'.snd')))

private theorem column_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Trio =>
    exclusiveColumn p.1 p.2) (encPair O T) B := by
  let o := fst O T
  let t := snd O T
  let neg : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  let ab := GuardImplicationTable.precedes_poly.comp (o.prod (t.fst'.prod (neg.comp t.snd'.fst')))
  let ac := GuardImplicationTable.precedes_poly.comp (o.prod (t.fst'.prod (neg.comp t.snd'.snd')))
  let bc := GuardImplicationTable.precedes_poly.comp (o.prod (t.snd'.fst'.prod (neg.comp t.snd'.snd')))
  exact bool_and' ab (bool_and' ac bc)

attribute [local irreducible] exclusiveColumn in
private theorem allowed_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Grid =>
    allowed p.1 p.2) (encPair O M) B := by
  let o := fst O M
  let m := snd O M
  exact bool_and' (column_poly.comp (o.prod m.fst'))
    (bool_and' (column_poly.comp (o.prod m.snd'.fst')) (column_poly.comp (o.prod m.snd'.snd')))

private theorem column_rows_poly : ComputableInPolyTime columnRows M G := by
  let p := id' (encIn := M)
  let e := Signed.equation_poly.comp render_poly
  exact cons' (e.comp p.fst') (cons' (e.comp p.snd'.fst') (cons' (e.comp p.snd'.snd') (const [])))

attribute [local irreducible] allowed columnRows transpose in
private theorem emit_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Grid =>
    emit p.1 p.2) (encPair O M) G := by
  let columns := transpose_poly.comp (snd O M)
  exact (allowed_poly.comp ((fst O M).prod columns)).ite (column_rows_poly.comp columns) (const [])

private theorem choose_rows_poly : ComputableInPolyTime chooseRows Ts Ms := by
  let P := encPair Js J
  let Q := encPair P J
  let ctx := fst Q J
  let c := snd Q J
  let a := ctx.fst'.snd'
  let b := ctx.snd'
  let eligible := bool_and' (unary_lt' a.snd' b.snd') (unary_lt' b.snd' c.snd')
  let chosen := filterWithInput (test := fun (p : (List (Trio × Nat) × (Trio × Nat)) × (Trio × Nat)) c =>
    decide (p.1.2.2 < p.2.2) && decide (p.2.2 < c.2))
    (fst P J).fst' eligible
  let stage3 := mapWithInput
    (f := fun (p : (List (Trio × Nat) × (Trio × Nat)) × (Trio × Nat)) c => (p.1.2.1,p.2.1,c.1))
    chosen (a.fst'.prod (b.fst'.prod c.fst'))
  let stage2 := flatMapWithInput
    (f := fun (p : List (Trio × Nat) × (Trio × Nat)) b =>
      (p.1.filter fun c => decide (p.2.2 < b.2) && decide (b.2 < c.2)).map fun c => (p.2.1,b.1,c.1))
    (fst Js J) stage3
  let stage1 := flatMapWithInput
    (f := fun (xs : List (Trio × Nat)) a =>
      xs.flatMap fun b => (xs.filter fun c => decide (a.2 < b.2) && decide (b.2 < c.2)).map fun c => (a.1,b.1,c.1))
    id' stage2
  exact stage1.comp (zipIdx T)

attribute [local irreducible] permutations in
private theorem alternatives_poly : ComputableInPolyTime alternatives M Ms := by
  let p := fst M T
  let t := snd M T
  let q := fst (encPair M T) T
  let w := snd (encPair M T) T
  let inner := mapWithInput (f := fun (p : Grid × Trio) c => (p.1.1,p.2,c))
    (permutations_poly.comp p.snd'.snd') (q.fst'.fst'.prod (q.snd'.prod w))
  exact flatMapWithInput (f := fun (g : Grid) b => (permutations g.2.2).map fun c => (g.1,b,c))
    (permutations_poly.comp (id' (encIn := M)).snd'.fst') inner

attribute [local irreducible] chooseRows alternatives emit in
theorem scan_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × List Trio => scan p.1 p.2)
    (encPair O Ts) G := by
  let plan := encPair O M
  let e := fst plan M
  let m := snd plan M
  let inner := flatMapWithInput (f := fun (p : GuardImplicationTable.Oracle × Grid) g => emit p.1 g)
    (alternatives_poly.comp (snd O M)) (emit_poly.comp (e.fst'.prod m))
  let base := fst (encPair O Ts) M
  let g := snd (encPair O Ts) M
  let joined := flatMapWithInput
    (f := fun (p : GuardImplicationTable.Oracle × List Trio) g => (alternatives g).flatMap (emit p.1))
    (choose_rows_poly.comp (snd O Ts)) (inner.comp (base.fst'.prod g))
  exact (AutarkyProfile.dedup_poly E).comp joined

attribute [local irreducible] scan rows in
theorem learned_poly : ComputableInPolyTime learned S G :=
  scan_poly.comp ((GuardImplicationTable.build_poly.comp (snd G F)).prod rows_poly)

attribute [local irreducible] learned in
theorem enrich_poly : ComputableInPolyTime enrich S S :=
  (listAppend' (fst G F) learned_poly).prod (snd G F)

#print axioms rows_poly
#print axioms scan_poly
#print axioms enrich_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Transposed
