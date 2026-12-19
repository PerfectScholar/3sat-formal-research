import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGridGlobal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev G := encNetwork
private abbrev D := encDemand
private abbrev Ds := encDemands
private abbrev W := encWire
private abbrev Ws := encWires
private abbrev E := encPair (encPair N U) U

private theorem name_poly {α : Type} {input : α ↪ List Bool} {v r c a : α → Nat}
    (hv : ComputableInPolyTime v input N) (hr : ComputableInPolyTime r input N)
    (hc : ComputableInPolyTime c input N) (ha : ComputableInPolyTime a input N) :
    ComputableInPolyTime (fun p => gridName (v p) (r p) (c p) (a p)) input N :=
  binary_pair' hv (binary_pair' hr (binary_pair' hc ha))

private theorem horiz_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => horiz p.1.1 p.1.2 p.2) E Ws := by
  let env := fst E U
  let num := env.fst'.fst'
  let row := unary_to_binary.comp env.fst'.snd'
  let col := unary_to_binary.comp (snd E U)
  let first := name_poly num row col (const 0)
  let last := name_poly num row (binary_add' col (const 1)) (const 0)
  let iter := unary_range' (unary_sub' (snd (encPair N U) U) (const 1))
  exact mapWithInput (f := fun (p : (Nat × Nat) × Nat) c => ((H p.1.1 p.1.2 c,H p.1.1 p.1.2 (c+1)),1))
    iter ((first.prod last).prod (const (encOut := N) 1))

private theorem rung_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => rungs p.1.1 p.1.2 p.2) E Ws := by
  let env := fst E U
  let num := env.fst'.fst'
  let row := unary_to_binary.comp env.fst'.snd'
  let col := unary_to_binary.comp (snd E U)
  let first := name_poly num row col (const 0)
  let last := name_poly num row col (const 1)
  exact mapWithInput (f := fun (p : (Nat × Nat) × Nat) c => ((H p.1.1 p.1.2 c,V p.1.1 p.1.2 c),1))
    (unary_range' (snd (encPair N U) U)) ((first.prod last).prod (const (encOut := N) 1))

private theorem vert_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => vert p.1.1 p.1.2 p.2) E Ws := by
  let env := fst E U
  let num := env.fst'.fst'
  let col := unary_to_binary.comp env.fst'.snd'
  let row := unary_to_binary.comp (snd E U)
  let first := name_poly num row col (const 1)
  let last := name_poly num (binary_add' row (const 1)) col (const 1)
  let iter := unary_range' (unary_sub' (snd (encPair N U) U) (const 1))
  exact mapWithInput (f := fun (p : (Nat × Nat) × Nat) r => ((V p.1.1 r p.1.2,V p.1.1 (r+1) p.1.2),1))
    iter ((first.prod last).prod (const (encOut := N) 1))

private theorem row_wires_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => rowWires p.1.1 p.1.2 p.2) E Ws :=
  listAppend' horiz_poly rung_poly

theorem grid_wires_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Nat => gridWires p.1.1 p.1.2 p.2) E Ws := by
  let env := fst E U
  let num := env.fst'.fst'
  let row := env.fst'.snd'
  let col := env.snd'
  let idx := snd E U
  let rowParams := (num.prod idx).prod col
  let colParams := (num.prod idx).prod row
  let rows := flatMapWithInput (f := fun (p : (Nat × Nat) × Nat) r => rowWires p.1.1 r p.2)
    (unary_range' (fst (encPair N U) U).snd') (row_wires_poly.comp rowParams)
  let cols := flatMapWithInput (f := fun (p : (Nat × Nat) × Nat) c => vert p.1.1 c p.1.2)
    (unary_range' (snd (encPair N U) U)) (vert_poly.comp colParams)
  exact listAppend' rows cols

private theorem height_poly : ComputableInPolyTime height G U :=
  unary_add' ((length_list D).comp (fst Ds Ws)) (const 1)

private theorem width_poly : ComputableInPolyTime width G U := by
  let d := (length_list D).comp (fst Ds Ws)
  let w := (length_list W).comp (snd Ds Ws)
  exact (unary_add' (unary_add' d w) w).of_enc_eq (fun q => by simp [width,ports,Nat.add_assoc])

private theorem owners_poly : ComputableInPolyTime owners G (encList N) :=
  (CanonicalResidual.AutarkyProfile.dedup_poly N).comp network_names_poly

private theorem inner_wires_poly : ComputableInPolyTime innerWires G Ws := by
  let env := fst G N
  let num := snd G N
  let row := height_poly.comp env
  let col := width_poly.comp env
  exact flatMapWithInput (f := fun q v => gridWires v (height q) (width q)) owners_poly
    (grid_wires_poly.comp ((num.prod row).prod col))

private theorem outer_demands_poly : ComputableInPolyTime outerDemands G Ds := by
  let record := fst D U
  let v := record.fst'
  let c := unary_to_binary.comp (snd D U)
  let port := name_poly v (const 0) c (const 1)
  exact (map (port.prod record.snd')).comp ((zipIdx D).comp (fst Ds Ws))

private theorem outer_wires_poly : ComputableInPolyTime outerWires G Ws := by
  let row := encPair W U
  let env := fst G row
  let item := snd G row
  let d := (length_list_binary D).comp env.fst'
  let w := (length_list_binary W).comp env.snd'
  let i := unary_to_binary.comp item.snd'
  let key := item.fst'.fst'
  let lo := name_poly key.fst' (const 0) (binary_add' d i) (const 1)
  let hi := name_poly key.snd' (const 0) (binary_add' (binary_add' d w) i) (const 1)
  exact mapWithInput (f := fun (q : Network) r => movedWire q.1.length q.2.length r)
    ((zipIdx W).comp (snd Ds Ws)) ((lo.prod hi).prod item.fst'.snd')

theorem unit_split_poly : ComputableInPolyTime splitNetwork G G :=
  outer_demands_poly.prod (listAppend' outer_wires_poly inner_wires_poly)

#print axioms grid_wires_poly
#print axioms unit_split_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.UnitGrid
