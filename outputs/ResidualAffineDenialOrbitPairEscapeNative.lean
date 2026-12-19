import ResidualAffineDenialOrbitPairEscape
import ResidualAffineDenialOrbitSparseHullNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encSystem encEqn encNames)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)

set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev G := encSystem
private abbrev K := encNames
private abbrev E := encEqn
private abbrev W := encBits
private abbrev Ws := encList W
private abbrev T := encPair G Ws
private abbrev D := encPair Ws U
private abbrev J := encPair E U
private abbrev I := encPair G (encPair T T)

private theorem read_poly : ComputableInPolyTime (fun p : Word × Nat => read p.1 p.2)
    (encPair W U) B :=
  listGetDWithInput (bitsToList.comp (fst W U)) (snd W U) false

private theorem constant_poly :
    ComputableInPolyTime (fun p : List Word × Nat => constant p.1 p.2) D B := by
  let env := fst D W
  let first := (headD (encA := W) []).comp env.fst'
  let bit := read_poly.comp (first.prod env.snd')
  let other := read_poly.comp ((snd D W).prod env.snd')
  exact allWithInput (test := fun (p : List Word × Nat) w => read w p.2 == read (p.1.headD []) p.2)
    (fst Ws U) (beq other bit)

private theorem candidate_poly :
    ComputableInPolyTime (fun p : List Word × (Eqn × Nat) => candidate p.1 p.2.1 p.2.2)
      (encPair Ws J) (encOption N) := by
  let item := snd Ws J
  let vars := encAffineEquation_vars_polyTime N item.fst'
  let size := (length_list N).comp vars
  let column := constant_poly.comp ((fst Ws J).prod item.snd')
  let allowed := bool_and' (beq size (const 1)) column
  let value := (headD (encA := N) 0).comp vars
  exact allowed.ite ((optionSome N).comp value) (const none)

theorem names_poly : ComputableInPolyTime names T K := by
  let ctx := fst T J
  let index := (zipIdx E).comp (fst G Ws)
  let mark := candidate_poly.comp (ctx.snd'.prod (snd T J))
  let hits := mapWithInput (f := fun (t : Table) (p : Eqn × Nat) => candidate t.2 p.1 p.2) index mark
  exact ((present_poly N).comp hits).of_enc_eq (fun t => by
    simp only [names,Function.comp_apply,List.filterMap_map]
    rfl)

theorem available_poly :
    ComputableInPolyTime (fun p : AffineRows.Equations × Table => available p.1 p.2) (encPair G T) K := by
  let A := encPair K K
  let ctx := fst A N
  let value := snd A N
  let test := bool_not.comp (contains ctx.fst' value)
  let keeping := filterWithInput (test := fun (p : List Nat × List Nat) v => !p.1.contains v) (snd K K) test
  let data := (AffineRows.labels_poly.comp (fst G T)).prod (names_poly.comp (snd G T))
  exact (AutarkyProfile.dedup_poly N).comp (keeping.comp data)

theorem enough_poly : ComputableInPolyTime (fun p : List Nat × List Nat => enough p.1 p.2) (encPair K K) B := by
  let l := fst K K
  let r := snd K K
  let size := length_list N
  let both := (AutarkyProfile.dedup_poly N).comp (listAppend' l r)
  exact bool_and' (bool_and' (unary_le' (const 2) (size.comp l)) (unary_le' (const 2) (size.comp r)))
    (unary_le' (const 3) (size.comp both))

theorem certifies_poly : ComputableInPolyTime certifies I B := by
  let base := fst G (encPair T T)
  let pair := snd G (encPair T T)
  let left := available_poly.comp (base.prod pair.fst')
  let right := available_poly.comp (base.prod pair.snd')
  let shared := unary_le' (const 2) ((length_list N).comp left)
  exact (beq pair.fst' pair.snd').ite shared (enough_poly.comp (left.prod right))

#print axioms names_poly
#print axioms certifies_poly

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape
