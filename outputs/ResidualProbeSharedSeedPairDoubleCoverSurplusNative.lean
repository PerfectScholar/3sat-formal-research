import ResidualProbeSharedSeedPairDoubleCoverSurplusDiscover

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Pivot (drop neighbors)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev M := encPair Ns Ns
private abbrev A := encPair Es N
private abbrev Z := encPair N M
private abbrev F := encPair Es Z

theorem marks_poly : ComputableInPolyTime (fun p : Edges × Nat => marks p.1 p.2) A M := by
  let residual := Components.drop_poly.comp ((fst Es N).prod Components.neighbors_poly)
  exact Components.neighbors_poly.prod (MatchingCover.recover_poly.comp (lifted_poly.comp residual))

private theorem layer_marks_poly : ComputableInPolyTime
    (fun p : (List Nat × List Nat) × Nat => (markedLeft p.1 p.2,markedRight p.1 p.2)) (encPair M N) (encPair B B) := by
  let list := fst M N
  let x := snd M N
  let upfront := contains list.fst' x
  let left := bool_or' upfront (contains list.snd' (left_poly.comp x))
  let right := bool_or' upfront (contains list.snd' (right_poly.comp x))
  exact left.prod right

theorem recovered_block_poly : ComputableInPolyTime (fun p : Edges × Nat => recoveredBlock p.1 p.2) A Z := by
  let D := encPair A M
  let input := fst D N
  let x := snd D N
  let marked := layer_marks_poly.comp (input.snd'.prod x)
  let all := vertices_poly.comp (fst A M).fst'
  have outside := filterWithInput (test := fun (p : (Edges × Nat) × (List Nat × List Nat)) v =>
    !(markedLeft p.2 v || markedRight p.2 v)) all
    (bool_not.comp ((bool_or' (fst B B) (snd B B)).comp marked))
  have forced := filterWithInput (test := fun (p : (Edges × Nat) × (List Nat × List Nat)) v =>
    markedLeft p.2 v && markedRight p.2 v) all ((bool_and' (fst B B) (snd B B)).comp marked)
  exact ((fst A M).snd'.prod (outside.prod forced)).comp (id'.prod marks_poly)

theorem eligible_poly : ComputableInPolyTime (fun p : Edges × Nat => eligible p.1 p.2) A B := by
  let g := fst Es N
  let v := snd Es N
  let loop := contains g (v.prod v)
  let charge := paid_relaxation_poly.comp (g.prod Components.neighbors_poly)
  let target := unary_add' ((length_list N).comp (vertices_poly.comp g)) (const 1)
  exact bool_and' (bool_not.comp loop) (beq charge target)

theorem anchor_poly : ComputableInPolyTime anchor Es (encOption N) :=
  findWithInput (test := eligible) vertices_poly eligible_poly

theorem discover_poly : ComputableInPolyTime discover Es (encOption Z) := by
  let chosen := optionMapWithInput (f := recoveredBlock) anchor_poly recovered_block_poly
  let existsPin := optionIsSome Tie.pick_poly
  exact (existsPin.ite (const none) chosen).of_enc_eq (fun _ => rfl)

theorem fold_poly : ComputableInPolyTime (fun p : Edges × Block => fold p.1 p.2) F Es := by
  let pair := fst F E
  let e := snd F E
  let head := pair.snd'.snd'.snd'
  let representative := pair.snd'.fst'
  let a := (contains head e.fst').ite representative e.fst'
  let b := (contains head e.snd').ite representative e.snd'
  let residual := Components.drop_poly.comp ((fst Es Z).prod (snd Es Z).snd'.fst')
  have renamed : ComputableInPolyTime
      (fun p : (Edges × Block) × (Nat × Nat) => (rename p.1.2 p.2.1,rename p.1.2 p.2.2))
      (encPair F E) E := (a.prod b).of_enc_eq (fun p => by
      by_cases left : p.2.1 ∈ p.1.2.2.2 <;> by_cases right : p.2.2 ∈ p.1.2.2.2 <;>
        simp [rename,left,right])
  exact mapWithInput (f := fun (p : Edges × Block) e => (rename p.2 e.1,rename p.2 e.2)) residual renamed

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
