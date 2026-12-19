import ResidualProbeSharedSeedPairCoverSignedInteractionPins

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins

open TwoPortPrices (Prices atMask)
open FactoredRewrite.Partial.Closure
open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ps := encPair N (encPair N (encPair N N))
private abbrev E := encPair N N
private abbrev T := encPair E Ps
private abbrev Ts := encRows
private abbrev Q := encQuery
private abbrev PlanCode := encPair Ns Ns
private abbrev Test := encPair Ts Ns
private abbrev Mask := encPair (encPair Q Ns) Ns

theorem free_rows_poly :
    ComputableInPolyTime (fun p : List Term × List Nat => freeRows p.1 p.2) Test Ts := by
  let held := (fst Test T).snd'
  let ends := (snd Test T).fst'
  let noLeft := bool_not.comp (contains held ends.fst')
  let noRight := bool_not.comp (contains held ends.snd')
  exact filterWithInput (test := fun (p : List Term × List Nat) (r : Term) =>
    !p.2.contains r.1.1 && !p.2.contains r.1.2) (fst Ts Ns) (bool_and' noLeft noRight)

theorem candidates_poly (cap : Nat) : ComputableInPolyTime (candidates cap) Ts (encList Ns) :=
  cons' (const []) ((ComplementSeparator.cuts_poly cap).comp names_poly)

theorem offer_poly :
    ComputableInPolyTime (fun p : List Term × List Nat => offer p.1 p.2) Test (encOption PlanCode) := by
  let found := find_frame_poly.comp free_rows_poly
  exact optionMapWithInput (f := fun (p : List Term × List Nat) (frame : List Nat) => (p.2,frame))
    found ((fst Test Ns).snd'.prod (snd Test Ns))

theorem locate_poly (cap : Nat) : ComputableInPolyTime (locate cap) Ts (encOption PlanCode) :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := offer) (candidates_poly cap) offer_poly

private theorem at_mask_poly :
    ComputableInPolyTime (fun p : Prices × (Bool × Bool) => atMask p.1 p.2.1 p.2.2)
      (encPair Ps (encPair B B)) N := by
  let t := fst Ps (encPair B B)
  let b := snd Ps (encPair B B)
  exact b.fst'.ite (b.snd'.ite t.snd'.snd'.snd' t.snd'.fst') (b.snd'.ite t.snd'.snd'.fst' t.fst')

private theorem pullback_poly {α : Type} {enc : α ↪ List Bool} {t : α → Prices}
    {x0 x1 y0 y1 : α → Bool}
    (pt : ComputableInPolyTime t enc Ps)
    (px0 : ComputableInPolyTime x0 enc B) (px1 : ComputableInPolyTime x1 enc B)
    (py0 : ComputableInPolyTime y0 enc B) (py1 : ComputableInPolyTime y1 enc B) :
    ComputableInPolyTime (fun a => (atMask (t a) (x0 a) (y0 a),atMask (t a) (x1 a) (y0 a),
      atMask (t a) (x0 a) (y1 a),atMask (t a) (x1 a) (y1 a))) enc Ps := by
  let value {x y : α → Bool} (hx : ComputableInPolyTime x enc B) (hy : ComputableInPolyTime y enc B) :=
    at_mask_poly.comp (pt.prod (hx.prod hy))
  exact (value px0 py0).prod ((value px1 py0).prod ((value px0 py1).prod (value px1 py1)))

private theorem one_pin_poly :
    ComputableInPolyTime (fun p : (List Nat × List Nat) × Term => pinned p.1.1 p.1.2 p.2)
      (encPair PlanCode T) T := by
  let known := fst PlanCode T
  let item := snd PlanCode T
  let u := item.fst'.fst'
  let v := item.fst'.snd'
  let fixedU (b : Bool) := (contains known.fst' u).ite (contains known.snd' u) (const b)
  let fixedV (b : Bool) := (contains known.fst' v).ite (contains known.snd' v) (const b)
  let table := pullback_poly item.snd' (fixedU false) (fixedU true) (fixedV false) (fixedV true)
  exact (item.fst'.prod table).of_enc_eq (fun _ => rfl)

private theorem one_condition_poly :
    ComputableInPolyTime (fun p : List Nat × Term => conditioned p.1.contains p.2) (encPair Ns T) T := by
  let known := fst Ns T
  let item := snd Ns T
  let u := contains known item.fst'.fst'
  let v := contains known item.fst'.snd'
  let table := pullback_poly item.snd' u (bool_not.comp u) v (bool_not.comp v)
  exact (item.fst'.prod table).of_enc_eq (fun _ => rfl)

attribute [local irreducible] pinned conditioned locate

theorem pinned_rows_poly :
    ComputableInPolyTime (fun p : (List Term × List Nat) × List Nat =>
      p.1.1.map (pinned p.1.2 p.2)) (encPair Test Ns) Ts := by
  let context := fst (encPair Test Ns) T
  let item := snd (encPair Test Ns) T
  have each : ComputableInPolyTime (fun p : ((List Term × List Nat) × List Nat) × Term =>
      pinned p.1.1.2 p.1.2 p.2) (encPair (encPair Test Ns) T) T :=
    (one_pin_poly.comp ((context.fst'.snd'.prod context.snd').prod item)).of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : (List Term × List Nat) × List Nat) r => pinned p.1.2 p.2 r)
    (fst Test Ns).fst' each

theorem conditioned_rows_poly :
    ComputableInPolyTime (fun p : List Term × List Nat => p.1.map (conditioned p.2.contains)) Test Ts := by
  let context := fst Test T
  let item := snd Test T
  have each : ComputableInPolyTime (fun p : (List Term × List Nat) × Term =>
      conditioned p.1.2.contains p.2) (encPair Test T) T :=
    (one_condition_poly.comp (context.snd'.prod item)).of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : List Term × List Nat) r => conditioned p.2.contains r)
    (fst Ts Ns) each

theorem scan_masks_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => scanMasks cap p.1 p.2) (encPair Q Ns) B := by
  let base := fst (encPair Q Ns) Ns
  let selected := snd (encPair Q Ns) Ns
  let retabled := pinned_rows_poly.comp ((base.fst'.fst'.prod base.snd').prod selected)
  have leaf : ComputableInPolyTime (fun p : (Query × List Nat) × List Nat =>
      decidePrepared (p.1.1.1.map (pinned p.1.2 p.2),p.1.1.2)) Mask B :=
    (decide_prepared_poly.comp (retabled.prod base.fst'.snd')).of_enc_eq (fun _ => rfl)
  exact anyWithInput (test := fun (p : Query × List Nat) (on : List Nat) =>
      decidePrepared (p.1.1.map (pinned p.2 on),p.1.2))
    ((Pendant.alternatives_poly cap).comp (snd Q Ns)) leaf

attribute [local irreducible] scanMasks

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption B) := by
  let normalized := (merge_poly.comp (fst Ts N)).prod (snd Ts N)
  let picked := (locate_poly cap).comp (fst Ts N)
  let q := fst Q PlanCode
  let plan := snd Q PlanCode
  let changed := conditioned_rows_poly.comp (q.fst'.prod plan.snd')
  have leaf : ComputableInPolyTime (fun p : Query × Plan =>
      scanMasks cap (p.1.1.map (conditioned p.2.2.contains),p.1.2) p.2.1) (encPair Q PlanCode) B :=
    ((scan_masks_poly cap).comp ((changed.prod q.snd').prod plan.fst')).of_enc_eq (fun _ => rfl)
  exact (optionMapWithInput (f := fun (q : Query) (p : Plan) =>
    scanMasks cap (q.1.map (conditioned p.2.contains),q.2) p.1) picked leaf).comp normalized

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins
