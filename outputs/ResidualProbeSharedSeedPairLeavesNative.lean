import ResidualProbeSharedSeedPairLeaves

/-! Charge the simultaneous leaf scan, reduction, and guarded decision in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)
open Pivot (drop neighbors)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := Grouped.encNames
private abbrev G := Grouped.encGroups
private abbrev Q := encPair G Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev D := encPair Es N
private abbrev O := encOption N

set_option maxHeartbeats 1400000

theorem mate_poly : ComputableInPolyTime (fun p : Edges × Nat => mate p.1 p.2) D O := by
  let names := fst Ns N
  let v := snd Ns N
  let first := listGetDWithInput names (const (encOut := U) 0) (0 : Nat)
  have singleton := beq ((length_list N).comp names) (const (encOut := U) 1)
  have distinct := ComputableInPolyTime.bne v first
  have scan := (bool_and' singleton distinct).ite ((optionSome N).comp first) (const none)
  have run := scan.comp (Components.neighbors_poly.prod (snd Es N))
  apply run.of_enc_eq
  intro p
  cases h : neighbors p.1 p.2 with
  | nil => simp [mate,h]
  | cons a as =>
    cases as with
    | nil => simp [mate,h,List.getD]
    | cons b bs => simp [mate,h,List.getD]

theorem offer_poly : ComputableInPolyTime (fun p : Edges × Nat => offer p.1 p.2) D O := by
  let input := fst D N
  let u := snd D N
  have lookup := mate_poly.comp (input.fst'.prod u)
  have missing := bool_not.comp (optionIsSome lookup)
  have order := binary_lt' u input.snd'
  have callback := (bool_or' missing order).ite ((optionSome N).comp u) (const none)
  have follow : ComputableInPolyTime (fun z : (Edges × Nat) × Nat =>
      if (mate z.1.1 z.2).isNone || decide (z.2 < z.1.2) then some z.2 else none) (encPair D N) O :=
    callback.of_enc_eq (fun z => by cases h : mate z.1.1 z.2 <;> simp [h])
  have result := optionElimWithInput (body := fun (p : Edges × Nat) u =>
    if (mate p.1 u).isNone || decide (u < p.2) then some u else none) mate_poly (const none) follow
  exact result.of_enc_eq (fun p => by cases h : mate p.1 p.2 <;> simp [offer,h])

theorem hubs_poly : ComputableInPolyTime hubs Es Ns := by
  have offered := optionElimWithInput (body := fun (_ : Edges × Nat) u => [u])
    offer_poly (const []) (cons' (snd D N) (const []))
  have lists : ComputableInPolyTime (fun p : Edges × Nat => (offer p.1 p.2).toList) D Ns :=
    offered.of_enc_eq (fun p => by cases offer p.1 p.2 <;> simp [Option.toList])
  have raw := flatMapWithInput (f := fun (es : Edges) v => (offer es v).toList) vertices_poly lists
  exact ((AutarkyProfile.dedup_poly N).comp raw).of_enc_eq
    (fun es => by simp only [hubs,List.filterMap_eq_flatMap_toList,Function.comp_apply])

theorem reduced_poly : ComputableInPolyTime reduced Es (encPair Es U) := by
  have state : ComputableInPolyTime (fun es : Edges => (es,hubs es)) Es (encPair Es Ns) :=
    id'.prod hubs_poly
  have fromState : ComputableInPolyTime (fun p : Edges × List Nat => (drop p.1 p.2,p.2.length))
      (encPair Es Ns) (encPair Es U) :=
    Components.drop_poly.prod ((length_list N).comp (snd Es Ns))
  exact (fromState.comp state).of_enc_eq (fun _ => rfl)

theorem minimum_poly : ComputableInPolyTime minimum Es (encOption U) := by
  let X := encPair Es U
  let S := encPair Es X
  let graph := fst Es U
  let count := (fst X U).snd'
  have simple := optionMapWithInput (f := fun (q : Edges × Nat) n => q.2 + n)
    (Star.minimum_poly.comp graph) (unary_add' count (snd X U))
  let baseline := Star.minimum_poly.comp (fst Es X)
  have withFallback := optionElimWithInput (body := fun (_ : Edges × (Edges × Nat)) n => some n)
    (simple.comp (snd Es X)) baseline ((optionSome U).comp (snd S U))
  have noneSelected := beq (snd Es X).snd' (const 0)
  have result := (noneSelected.ite baseline withFallback).comp (id'.prod reduced_poly)
  exact result.of_enc_eq (fun es => by
    by_cases z : (hubs es).length = 0 <;>
      cases h : Star.minimum (drop es (hubs es)) <;> simp [minimum,reduced,z,h])

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let rows := normalized_poly.comp (fst Q N)
  let fixed := singles_poly.comp rows
  let live := residual_poly.comp (rows.prod fixed)
  have empty : ComputableInPolyTime (fun gs : Groups => gs.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) id' ((listIsEmpty' N).comp (snd G Ns))
  let cost := minimum_poly.comp (edges_poly.comp live)
  let used := (length_list N).comp (fixed.comp (fst Z U))
  let combined := unary_add' used (snd Z U)
  have compare := binary_le' (unary_to_binary.comp combined) (fst Z U).snd'
  have result := optionMapWithInput (f := fun (q : Input × Nat) d => decide
    ((singles (normalized q.1)).length + d ≤ q.2)) cost compare
  exact (empty.comp rows).ite Star.within_poly ((pair_only_poly.comp live).ite result (const none))

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Leaves
