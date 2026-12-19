import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangleEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.ZeroDemand

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev G := encNetwork
private abbrev D := encDemand
private abbrev Ds := encDemands
private abbrev W := encWire
private abbrev Ws := encWires
private abbrev K := encPair N N
private abbrev Q := encPair N G
private abbrev P := encPair D (encPair D D)

private theorem touches_poly :
    ComputableInPolyTime (fun p : (Nat × Network) × (Key × Nat) => touches p.1.1 p.2)
      (encPair Q W) encBool := by
  let center := (fst Q W).fst'
  let row := (snd Q W).fst'
  exact bool_or' (beq row.fst' center) (beq row.snd' center)

private theorem residual_poly :
    ComputableInPolyTime (fun p : Nat × Network => residual p.1 p.2) Q G := by
  let raw := snd N G
  let keep := filterWithInput (test := fun (p : Nat × Network) e => !touches p.1 e)
    raw.snd' (bool_not.comp touches_poly)
  exact raw.fst'.prod keep

private theorem center_rows_poly :
    ComputableInPolyTime (fun p : Nat × Network => centerRows p.1 p.2) Q Ds := by
  let raw := snd N G
  let list := filterWithInput (test := fun (p : Nat × Network) e => touches p.1 e)
    raw.snd' touches_poly
  let center := (fst Q W).fst'
  let item := snd Q W
  let a := item.fst'.fst'
  let b := item.fst'.snd'
  let term := ((beq a center).ite b a).prod item.snd'
  exact mapWithInput (f := fun (p : Nat × Network) w => neighbor p.1 w) list
    (term.of_enc_eq (fun p => by simp [neighbor]))

private theorem eligible_poly :
    ComputableInPolyTime (fun p : Nat × Network => eligible p.1 p.2) Q encBool := by
  let raw := snd N G
  let center := (fst Q D).fst'
  let key := (snd Q D).fst'
  let absent := bool_not.comp (anyWithInput (test := fun (p : Nat × Network) d => d.1 == p.1)
    raw.fst' (beq key center))
  let size := (length_list_binary D).comp center_rows_poly
  let small := binary_le' size (const 3)
  let away := allWithInput (test := fun (p : Nat × Network) d => d.1 != p.1)
    center_rows_poly (bne key center)
  exact bool_and' (bool_and' absent small) away

private theorem read_padded_poly (i : Nat) :
    ComputableInPolyTime (fun p : Nat × Network => (centerRows p.1 p.2).getD i (p.1+1,0)) Q D := by
  let lookup := listGetD_binary (encA := D) (0,0) center_rows_poly (const i)
  let size := (length_list_binary D).comp center_rows_poly
  let fallback := (binary_add' (fst N G) (const 1)).prod (const (encOut := N) 0)
  refine ((binary_lt' (const i) size).ite lookup fallback).of_enc_eq (fun p => ?_)
  simp only [Function.comp_apply]
  by_cases hit : i < (centerRows p.1 p.2).length
  · simp [hit]
  · simp [hit]

private theorem packet_poly :
    ComputableInPolyTime (fun p : Nat × Network => paddedPacket p.1 (centerRows p.1 p.2)) Q P :=
  (read_padded_poly 0).prod ((read_padded_poly 1).prod (read_padded_poly 2))

private theorem double_weight_poly {α : Type} (A : α ↪ List Bool) :
    ComputableInPolyTime (doubleWeight : α × Nat → α × Nat) (encPair A N) (encPair A N) :=
  (fst A N).prod (binary_mul' (const 2) (snd A N))

private theorem triangle_wires_poly : ComputableInPolyTime triangleWires P Ws := by
  let first := fst D (encPair D D)
  let second := (snd D (encPair D D)).fst'
  let third := (snd D (encPair D D)).snd'
  let a := first.snd'
  let b := second.snd'
  let c := third.snd'
  let x := binary_min' a (binary_add' b c)
  let y := binary_min' b (binary_add' a c)
  let z := binary_min' c (binary_add' a b)
  let ab := (first.fst'.prod second.fst').prod (binary_sub' (binary_add' x y) z)
  let ac := (first.fst'.prod third.fst').prod (binary_sub' (binary_add' x z) y)
  let bc := (second.fst'.prod third.fst').prod (binary_sub' (binary_add' y z) x)
  exact cons' ab (cons' ac (cons' bc (const [])))

theorem triangle_network_poly :
    ComputableInPolyTime (fun p : Network × StarPacket => triangleNetwork p.1 p.2)
      (encPair G P) G := by
  let raw := fst G P
  let ds := (map (double_weight_poly N)).comp raw.fst'
  let ws := (map (double_weight_poly K)).comp raw.snd'
  exact ds.prod (listAppend' ws (triangle_wires_poly.comp (snd G P)))

theorem eliminate_poly :
    ComputableInPolyTime (fun p : Nat × Network => eliminate p.1 p.2) Q (encOption G) := by
  let out := triangle_network_poly.comp (residual_poly.prod packet_poly)
  exact eligible_poly.ite ((optionSome G).comp out) (const none)

theorem triangle_controls :
    (eliminate 0 ([(1,1)], [((0,1),3),((2,0),2),((0,3),1)])).isSome = true ∧
    eliminate 0 ([(0,1)], [((0,1),3),((0,2),2),((0,3),1)]) = none ∧
    eliminate 0 ([], [((0,1),1),((0,2),1),((0,3),1),((0,4),1)]) = none ∧
    (eliminate 0 ([], [((0,1),1),((0,2),1)])).isSome = true := by decide

#print axioms triangle_network_poly
#print axioms eliminate_poly
#print axioms triangle_controls

end ZeroDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
