import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCutRowAggregation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.RowAggregation

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev G := encNetwork
private abbrev D := encDemand
private abbrev Ds := encDemands
private abbrev K := encKey
private abbrev W := encWire
private abbrev Ws := encWires

private theorem weight_at_poly {α : Type} [DecidableEq α] (A : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List (α × Nat) × α => weightAt p.1 p.2)
      (encPair (encList (encPair A N)) A) N := by
  let R := encPair A N
  let Rs := encList R
  let E := encPair Rs A
  let k := (fst E R).snd'
  let row := snd E R
  let picked := filterWithInput (test := fun (p : List (α × Nat) × α) r => r.1 == p.2)
    (fst Rs A) (beq row.fst' k)
  exact binary_sum.comp ((map (snd A N)).comp picked)

theorem merge_rows_poly {α : Type} [DecidableEq α] (A : α ↪ List Bool) :
    ComputableInPolyTime (mergeRows (α := α)) (encList (encPair A N)) (encList (encPair A N)) := by
  let R := encPair A N
  let Rs := encList R
  let keys := (CanonicalResidual.AutarkyProfile.dedup_poly A).comp (map (fst A N))
  let row := (snd Rs A).prod (weight_at_poly A)
  let gathered := mapWithInput (f := fun (rows : List (α × Nat)) k => (k,weightAt rows k)) keys row
  exact (filter (bne (snd A N) (const 0))).comp gathered

private theorem oriented_poly : ComputableInPolyTime oriented W W := by
  let pair := fst K N
  let a := pair.fst'
  let b := pair.snd'
  let w := snd K N
  exact ((binary_le' a b).ite id' ((b.prod a).prod w)).of_enc_eq (fun p => by simp [oriented,Prod.swap])

private theorem simple_wires_poly : ComputableInPolyTime simpleWires Ws Ws :=
  (merge_rows_poly K).comp ((filter (bne (fst K N).fst' (fst K N).snd')).comp (map oriented_poly))

theorem compact_poly : ComputableInPolyTime compact G G :=
  ((merge_rows_poly N).comp (fst Ds Ws)).prod (simple_wires_poly.comp (snd Ds Ws))

private def repeatedExample : Network :=
  ([(1,1),(2,1),(3,1)],[((0,1),1),((1,0),1),((0,2),2),((0,3),2)])

private def distinctExample : Network :=
  ([(1,1),(2,1),(3,1),(4,1)],[((0,1),1),((0,2),1),((0,3),1),((0,4),1)])

theorem compact_controls :
    ZeroDemand.eligible 0 repeatedExample = false ∧
    DominantCut.gate repeatedExample 0 1 = false ∧
    ZeroDemand.eligible 0 (compact repeatedExample) = true ∧
    (ZeroDemand.eliminateClean 0 (compact repeatedExample)).isSome = true ∧
    ZeroDemand.eligible 0 (compact distinctExample) = false := by decide

#print axioms merge_rows_poly
#print axioms compact_poly
#print axioms compact_controls

end RowAggregation
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
