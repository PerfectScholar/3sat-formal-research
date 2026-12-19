import ResidualProbeSharedSeedPairCoverEliminateBlockPartition
import ResidualProbeSharedSeedPairCoverEliminateOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev S := encList Ns
private abbrev Parts := encList S
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev M := encOption Ns
private abbrev Offers := encList M
private abbrev Input := encPair N S
private abbrev PivotArg := encPair Input N
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList T

set_option maxHeartbeats 1450000

private theorem fold_first {A O : Type} (offer : A → Option O) (xs : List A) (seen : Option O) :
    xs.foldl (fun old a => old.orElse (fun _ => offer a)) seen = seen.orElse (fun _ => xs.findSome? offer) := by
  induction xs generalizing seen with
  | nil => cases seen <;> rfl
  | cons a rest ih =>
    rw [List.foldl_cons,ih]
    cases seen with
    | some o => rfl
    | none => cases h : offer a <;> simp [h]

theorem findSome_poly {A C O : Type} {encA : A ↪ List Bool} {encC : C ↪ List Bool}
    {encO : O ↪ List Bool} {xs : C → List A} {offer : C → A → Option O}
    (listTime : ComputableInPolyTime xs encC (encList encA))
    (tryTime : ComputableInPolyTime (fun p : C × A => offer p.1 p.2) (encPair encC encA) (encOption encO)) :
    ComputableInPolyTime (fun c => (xs c).findSome? (offer c)) encC (encOption encO) := by
  let M := encOption encO
  let ctx := fst (encPair encC M) encA
  let a := snd (encPair encC M) encA
  have tryIt := tryTime.comp (ctx.fst'.prod a)
  have keep := (optionSome encO).comp (snd (encPair (encPair encC M) encA) encO)
  have step := optionElimWithInput (body := fun (_ : (C × Option O) × A) v => some v) ctx.snd' tryIt keep
  have scans : ComputableInPolyTime
      (fun p : (C × Option O) × A => p.1.2.orElse (fun _ => offer p.1.1 p.2))
      (encPair (encPair encC M) encA) M :=
    step.of_enc_eq (fun p => by cases p.1.2 <;> rfl)
  have upper := (mapWithInput (f := offer) listTime tryTime).polyBounded_length
  have loop := foldlWith_of_bounded_growth (step := fun p old a => old.orElse (fun _ => offer p a))
    id' listTime (const (encOut := M) none) scans upper (fun c seen a there => by
      cases seen with
      | some v => simp
      | none =>
        have small := length_le_encList_of_mem M (List.mem_map_of_mem (f := offer c) there)
        exact small.trans (Nat.le_add_left ..))
  exact loop.of_enc_eq (fun c => by rw [fold_first]; rfl)

theorem trim_poly : ComputableInPolyTime (fun p : Scope.Scopes × Nat => trim p.1 p.2) (encPair S N) S :=
  cons' Scope.boundary_poly Scope.outsideTime

theorem tryFirst_poly : ComputableInPolyTime
    (fun p : (Nat × Scope.Scopes) × Nat => tryFirst p.1.1 p.1.2 p.2) PivotArg M := by
  let ctx := fst Input N
  let v := snd Input N
  have request := ctx.snd'.prod v
  have size := unary_to_binary.comp ((length_list N).comp (Scope.boundary_poly.comp request))
  have fit := binary_le' size ctx.fst'
  have tail := Order.schedule_poly.comp (ctx.fst'.prod (trim_poly.comp request))
  have offered := optionMapWithInput (f := fun (p : (Nat × Scope.Scopes) × Nat) order => p.2::order)
    tail (cons' (fst PivotArg Ns).snd' (snd PivotArg Ns))
  exact (fit.ite offered (const none)).of_enc_eq (fun _ => by simp [tryFirst,Function.comp_def])

attribute [local irreducible] tryFirst Order.schedule

theorem repair_poly : ComputableInPolyTime (fun p : Nat × Scope.Scopes => repair p.1 p.2) Input M := by
  have scan := findSome_poly (offer := fun (p : Nat × Scope.Scopes) v => tryFirst p.1 p.2 v)
    (Scope.names_poly.comp (snd N S)) tryFirst_poly
  have attempt := optionElimWithInput (body := fun (_ : Nat × Scope.Scopes) order => some order)
    Order.schedule_poly scan ((optionSome Ns).comp (snd Input Ns))
  exact attempt.of_enc_eq (fun p => by cases h : Order.schedule p.1 p.2 <;> simp [repair,h])

private theorem star_poly : ComputableInPolyTime star Ns Es := by
  have head := ComputableInPolyTime.head? (encL := Ns) N
  let arg := fst Ns N
  let root := snd Ns N
  let child := snd (encPair Ns N) N
  have pairs := mapWithInput (f := fun (p : List Nat × Nat) x => (p.2,x)) arg
    (((fst (encPair Ns N) N).snd').prod child)
  have compiled := optionElimWithInput (body := fun (r : List Nat) h => r.map fun x => (h,x))
    head (const (encOut := Es) []) pairs
  exact compiled.of_enc_eq (fun r => by cases r <;> rfl)

theorem supportEdges_poly : ComputableInPolyTime supportEdges S Es :=
  flatMapWithInput (f := fun (_ : Scope.Scopes) r => star r) id' (star_poly.comp (snd S Ns))

attribute [local irreducible] supportEdges Scope.names

theorem groups_poly : ComputableInPolyTime groups S S := by
  exact (CoverAdditive.parts_poly.comp (supportEdges_poly.prod Scope.names_poly)).of_enc_eq (fun _ => rfl)

private theorem blockScopes_poly : ComputableInPolyTime (fun p : Scope.Scopes × List Nat => blockScopes p.1 p.2)
    (encPair S Ns) S := by
  let req := encPair S Ns
  let state := encPair req Ns
  let scope := snd req Ns
  let vertex := snd state N
  have subset := allWithInput (test := fun (p : (Scope.Scopes × List Nat) × List Nat) x => p.1.2.contains x)
    scope (contains (fst state N).fst'.snd' vertex)
  have filled := bool_not.comp ((listIsEmpty' N).comp scope)
  have scan := filterWithInput (test := fun (p : Scope.Scopes × List Nat) (r : List Nat) =>
    !r.isEmpty && r.all p.2.contains) (fst S Ns) (bool_and' filled subset)
  exact scan.of_enc_eq (fun _ => rfl)

theorem blocks_poly : ComputableInPolyTime blocks S Parts :=
  mapWithInput (f := fun ss r => blockScopes ss r) groups_poly blockScopes_poly

private theorem combine_poly : ComputableInPolyTime combine Offers M := by
  have all := allWithInput (test := fun (_ : List (Option (List Nat))) v => v.isSome)
    id' (optionIsSome (snd Offers M))
  let item := snd Offers M
  have one := optionGetDWithInput item (const ([] : List Nat))
  have joined := flatMapWithInput (f := fun (_ : List (Option (List Nat))) v => v.getD []) id' one
  exact all.ite ((optionSome Ns).comp joined) (const none)

theorem combineTime : ComputableInPolyTime combine Offers M := combine_poly

attribute [local irreducible] repair blocks

theorem blockSchedule_poly : ComputableInPolyTime (fun p : Nat × Scope.Scopes => blockSchedule p.1 p.2)
    Input M := by
  have pieces := blocks_poly.comp (snd N S)
  have offers := mapWithInput (f := fun (p : Nat × Scope.Scopes) b => repair p.1 b) pieces
    (repair_poly.comp ((fst Input S).fst'.prod (snd Input S)))
  exact combine_poly.comp offers

theorem erase_poly : ComputableInPolyTime Scope.erase Net S :=
  map (fst Ns (encList (encPair Ns N)))

attribute [local irreducible] blockSchedule Order.answer

theorem solve_poly (width : Nat) : ComputableInPolyTime
    (fun p : Nat × Network => solve p.1 width p.2) (encPair N Net) (encOption B) := by
  let ctx := encPair N Net
  have planned := blockSchedule_poly.comp ((const width).prod (erase_poly.comp (snd N Net)))
  have replay := (Order.answer_poly width).comp ((fst ctx Ns).prod (snd ctx Ns))
  exact (optionElimWithInput (body := fun (p : Nat × Network) order =>
    Order.answer p.1 width order p.2) planned (const none) replay).of_enc_eq (fun p => by
      cases h : blockSchedule width (Scope.erase p.2) <;> simp [solve,h,Function.comp_apply])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
