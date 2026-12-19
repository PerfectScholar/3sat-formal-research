import ResidualProbeSharedSeedPairCoverEliminateHeldOrder
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Held

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverEliminate.Scope (Scopes)
open Blocks (trim)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev S := encList Ns
private abbrev M := encOption Ns
private abbrev Config := encPair Ns N
private abbrev Input := encPair Config S
private abbrev State := encPair S Ns
private abbrev Pivot := encPair Input N
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList T

set_option maxHeartbeats 1700000

theorem privateOf_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => privateOf p.1 p.2) (encPair Ns Ns) Ns := by
  let ctx := fst (encPair Ns Ns) N
  let x := snd (encPair Ns Ns) N
  exact filterWithInput (test := fun (p : List Nat × List Nat) x => !p.1.contains x)
    (snd Ns Ns) (bool_not.comp (contains ctx.fst' x))

private theorem privateNames_poly :
    ComputableInPolyTime (fun p : List Nat × Scopes => privateNames p.1 p.2) (encPair Ns S) Ns :=
  privateOf_poly.comp ((fst Ns S).prod (Scope.names_poly.comp (snd Ns S)))

private theorem pick_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Scopes => pick p.1.1 p.1.2 p.2) Input (encOption N) := by
  let ctx := fst Input N
  let v := snd Input N
  have neighbors := Scope.boundary_poly.comp (ctx.snd'.prod v)
  have size := unary_to_binary.comp ((length_list N).comp neighbors)
  have active := privateNames_poly.comp ((fst Config S).fst'.prod (snd Config S))
  exact findWithInput (test := fun (p : (List Nat × Nat) × Scopes) v => decide ((Scope.boundary p.2 v).length ≤ p.1.2))
    active (binary_le' size ctx.fst'.snd')

private theorem record_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × (Scopes × List Nat) => record p.1.1 p.1.2 p.2)
      (encPair Config State) State := by
  let job := encPair Config State
  let ctx := fst job N
  let v := snd job N
  have chosen := pick_poly.comp ((fst Config State).prod (snd Config State).fst')
  have updated := Blocks.trim_poly.comp (ctx.snd'.fst'.prod v)
  have saved := cons' v ctx.snd'.snd'
  have built := optionElimWithInput (body := fun (p : (List Nat × Nat) × (Scopes × List Nat)) v =>
    (trim p.2.1 v,v :: p.2.2)) chosen (snd Config State) (updated.prod saved)
  exact built.of_enc_eq (fun p => by cases hit : pick p.1.1 p.1.2 p.2.1 <;> simp [record,hit])

private theorem trim_storage (ss : Scopes) (v count bits : Nat) (small : (Scope.names ss).length ≤ count)
    (labels : ∀ x ∈ Scope.names ss, (N x).length ≤ bits) :
    (S (trim ss v)).length ≤ (S ss).length + (2*(count*(2*bits+1))+1) := by
  have widthBound := ((Scope.boundary_nodup ss v).length_le_of_subset (Scope.boundary_inside ss v)).trans small
  have row : (Ns (Scope.boundary ss v)).length ≤ count*(2*bits+1) :=
    (length_encList_le N (Scope.boundary ss v) (fun x hx => labels x (Scope.boundary_inside ss v hx))).trans
      (Nat.mul_le_mul_right _ widthBound)
  have kept : (S (Scope.outside ss v)).length ≤ (S ss).length :=
    length_encList_sublist Ns List.filter_sublist
  have addRow : (S (trim ss v)).length = 2*(Ns (Scope.boundary ss v)).length+1+(S (Scope.outside ss v)).length := by
    simp only [trim,length_encList,List.map_cons,List.sum_cons]
  rw [addRow]
  omega

private theorem trace_poly : ComputableInPolyTime
    (fun p : (List Nat × Nat) × Scopes => trace p.1.1 p.1.2 (privateNames p.1.1 p.2).length p.2)
      Input State := by
  let source := snd Config S
  let declared := Scope.names_poly.comp source
  let namesCount := (length_list N).comp declared
  let selected := privateNames_poly.comp ((fst Config S).fst'.prod source)
  let rounds := (length_list N).comp selected
  let labelBits (p : (List Nat × Nat) × Scopes) := (Ns (Scope.names p.2)).length
  let row (p : (List Nat × Nat) × Scopes) := 2*labelBits p + 1
  let growth (p : (List Nat × Nat) × Scopes) := 2*((Scope.names p.2).length*row p)+1
  let invariant (p : (List Nat × Nat) × Scopes) (used : List Nat) (s : Scopes × List Nat) :=
    Scope.names s.1 ⊆ Scope.names p.2 ∧
      (S s.1).length ≤ (S p.2).length + used.length*growth p ∧
      (Ns s.2).length ≤ used.length*row p
  have rowSize : PolyBounded (fun p => (Input p).length) row :=
    ((PolyBounded.const 2).mul declared.polyBounded_length).add (.const 1)
  have each : PolyBounded (fun p => (Input p).length) growth :=
    ((PolyBounded.const 2).mul (namesCount.polyBounded.mul rowSize)).add (.const 1)
  have shape := source.polyBounded_length.add (rounds.polyBounded.mul each)
  have traceBits := (((PolyBounded.const 2).mul shape).add (.const 1)).add (rounds.polyBounded.mul rowSize)
  have tick : ComputableInPolyTime
      (fun p : ((List Nat × Nat) × (Scopes × List Nat)) × Nat => record p.1.1.1 p.1.1.2 p.1.2)
      (encPair (encPair Config State) N) State :=
    record_poly.comp (fst (encPair Config State) N)
  have steps := (foldlWith_spec (step := fun (ctx : List Nat × Nat) s (_ : Nat) => record ctx.1 ctx.2 s)
    (fst Config S) selected (source.prod (const (encOut := Ns) [])) tick invariant ?_ ?_ traceBits ?_).1
  · exact steps.of_enc_eq (fun _ => by rw [List.foldl_const]; rfl)
  · intro p
    exact ⟨fun _ h => h,by simp,by simp⟩
  · intro p used s _ _ ih
    obtain ⟨sub,old,order⟩ := ih
    have labels (x : Nat) (hx : x ∈ Scope.names s.1) : (N x).length ≤ labelBits p :=
      length_le_encList_of_mem N (sub hx)
    have small := (List.nodup_dedup _).length_le_of_subset sub
    have grow : (S (record p.1.1 p.1.2 s).1).length ≤ (S s.1).length + growth p := by
      cases hit : pick p.1.1 p.1.2 s.1 with
      | none => simp [record,hit]
      | some v =>
        simpa only [record,hit] using
          (show (S (trim s.1 v)).length ≤ (S s.1).length + growth p from
            trim_storage s.1 v _ _ small labels)
    have keeps : Scope.names (record p.1.1 p.1.2 s).1 ⊆ Scope.names p.2 := by
      cases hit : pick p.1.1 p.1.2 s.1 with
      | none => simpa only [record,hit] using sub
      | some v => exact fun _ hx => sub (Blocks.trim_inside (by simpa only [record,hit] using hx))
    have saved : (Ns (record p.1.1 p.1.2 s).2).length ≤ (Ns s.2).length + row p := by
      cases hit : pick p.1.1 p.1.2 s.1 with
      | none => simp [record,hit]
      | some v =>
        have bits := labels v (pick_valid hit).1
        simp only [record,hit,length_encList,List.map_cons,List.sum_cons]
        unfold row
        omega
    exact ⟨keeps,by
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      exact (grow.trans (Nat.add_le_add_right old _)).trans_eq (Nat.add_assoc ..),by
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      exact saved.trans (Nat.add_le_add_right order _)⟩
  · intro p used s part hs
    have bound := part.length_le
    rw [length_encPair]
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hs.2.1.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _))) _)
      (hs.2.2.trans (Nat.mul_le_mul_right _ bound))

attribute [local irreducible] trace

theorem sweep_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Scopes => sweep p.1.1 p.1.2 p.2) Input M := by
  let ctx := fst Input State
  let saved := snd Input State
  have current := privateNames_poly.comp (ctx.fst'.fst'.prod saved.fst')
  have empty := (listIsEmpty' N).comp current
  have order := (listReverse N).comp saved.snd'
  exact ((empty.ite ((optionSome Ns).comp order) (const none)).comp (id'.prod trace_poly)).of_enc_eq
    (fun _ => rfl)

private theorem tryFirst_poly :
    ComputableInPolyTime (fun p : ((List Nat × Nat) × Scopes) × Nat => tryFirst p.1.1.1 p.1.1.2 p.1.2 p.2)
      Pivot M := by
  let ctx := fst Input N
  let v := snd Input N
  have request := ctx.snd'.prod v
  have size := unary_to_binary.comp ((length_list N).comp (Scope.boundary_poly.comp request))
  have fit := binary_le' size ctx.fst'.snd'
  have tail := sweep_poly.comp (ctx.fst'.prod (Blocks.trim_poly.comp request))
  have offered := optionMapWithInput (f := fun (p : ((List Nat × Nat) × Scopes) × Nat) order => p.2::order)
    tail (cons' (fst Pivot Ns).snd' (snd Pivot Ns))
  exact (fit.ite offered (const none)).of_enc_eq (fun _ => by simp [tryFirst,Function.comp_apply])

attribute [local irreducible] tryFirst sweep

theorem repair_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Scopes => repair p.1.1 p.1.2 p.2) Input M := by
  have active := privateNames_poly.comp ((fst Config S).fst'.prod (snd Config S))
  have scan := Blocks.findSome_poly (offer := fun (p : (List Nat × Nat) × Scopes) v =>
    tryFirst p.1.1 p.1.2 p.2 v) active tryFirst_poly
  have attempt := optionElimWithInput (body := fun (_ : (List Nat × Nat) × Scopes) order => some order)
    sweep_poly scan ((optionSome Ns).comp (snd Input Ns))
  exact attempt.of_enc_eq (fun p => by cases h : sweep p.1.1 p.1.2 p.2 <;> simp [repair,h])

private theorem projected_poly :
    ComputableInPolyTime (fun p : List Nat × Scopes => projected p.1 p.2) (encPair Ns S) S :=
  mapWithInput (f := fun (p : List Nat × Scopes) row => privateOf p.1 row) (snd Ns S)
    (privateOf_poly.comp ((fst (encPair Ns S) Ns).fst'.prod (snd (encPair Ns S) Ns)))

attribute [local irreducible] privateOf

private theorem mount_poly : ComputableInPolyTime
    (fun p : (List Nat × Scopes) × List Nat => mount p.1.1 p.1.2 p.2) (encPair (encPair Ns S) Ns) S := by
  let ctx := encPair (encPair Ns S) Ns
  let row := snd ctx Ns
  let key := fst ctx Ns
  have reduced := privateOf_poly.comp (key.fst'.fst'.prod row)
  let test := encPair Ns Ns
  have subset := allWithInput (test := fun (p : List Nat × List Nat) x => p.1.contains x)
    (snd Ns Ns) (contains (fst test N).fst' (snd test N))
  have args := key.snd'.prod reduced
  have filled := bool_not.comp ((listIsEmpty' N).comp reduced)
  have check := bool_and' filled (subset.comp args)
  exact (filterWithInput (test := fun (p : (List Nat × Scopes) × List Nat) (r : List Nat) =>
    !(privateOf p.1.1 r).isEmpty && (privateOf p.1.1 r).all p.2.contains)
    (fst (encPair Ns S) Ns).snd' check).of_enc_eq (fun _ => rfl)

attribute [local irreducible] projected mount

theorem blocks_poly : ComputableInPolyTime (fun p : List Nat × Scopes => blocks p.1 p.2)
    (encPair Ns S) (encList S) :=
  mapWithInput (f := fun (p : List Nat × Scopes) group => mount p.1 p.2 group)
    (Blocks.groups_poly.comp projected_poly) mount_poly

attribute [local irreducible] blocks repair

theorem privateOrder_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Scopes => privateOrder p.1.1 p.1.2 p.2) Input M := by
  have parts := blocks_poly.comp ((fst Config S).fst'.prod (snd Config S))
  have offers := mapWithInput (f := fun (p : (List Nat × Nat) × Scopes) b => repair p.1.1 p.1.2 b) parts
    (repair_poly.comp ((fst Input S).fst'.prod (snd Input S)))
  exact Blocks.combineTime.comp offers

attribute [local irreducible] privateOrder

theorem atHub_poly : ComputableInPolyTime (fun p : (Nat × Scopes) × Nat => atHub p.1.1 p.1.2 p.2)
    (encPair (encPair N S) N) M := by
  let in₀ := encPair N S
  let arg := encPair in₀ N
  let ctx := fst in₀ N
  let hub := snd in₀ N
  have active := contains (Scope.names_poly.comp ctx.snd') hub
  have singleton := cons' hub (const (encOut := Ns) [])
  have privatePlan := privateOrder_poly.comp ((singleton.prod ctx.fst').prod ctx.snd')
  have joined := optionMapWithInput (f := fun (p : (Nat × Scopes) × Nat) order => order ++ [p.2])
    privatePlan (listAppend' (snd arg Ns) (cons' (fst arg Ns).snd' (const [])))
  exact (active.ite joined (const none)).of_enc_eq (fun _ => by simp [atHub,Function.comp_apply])

theorem schedule_poly : ComputableInPolyTime (fun p : Nat × Scopes => schedule p.1 p.2)
    (encPair N S) M :=
  Blocks.findSome_poly (offer := fun (p : Nat × Scopes) hub => atHub p.1 p.2 hub)
    (Scope.names_poly.comp (snd N S)) atHub_poly

attribute [local irreducible] schedule Order.answer

theorem solve_poly (width : Nat) : ComputableInPolyTime (fun p : Nat × Network => solve p.1 width p.2)
    (encPair N Net) (encOption B) := by
  let ctx := encPair N Net
  have planned := schedule_poly.comp ((const width).prod (Blocks.erase_poly.comp (snd N Net)))
  have replay := (Order.answer_poly width).comp ((fst ctx Ns).prod (snd ctx Ns))
  exact (optionElimWithInput (body := fun (p : Nat × Network) order =>
    Order.answer p.1 width order p.2) planned (const none) replay).of_enc_eq (fun p => by
      cases h : schedule width (Scope.erase p.2) <;> simp [solve,h,Function.comp_apply])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Held
