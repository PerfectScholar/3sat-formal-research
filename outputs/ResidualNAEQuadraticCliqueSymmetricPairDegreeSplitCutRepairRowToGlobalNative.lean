import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairRowToGlobalUnit

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand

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
private abbrev K := encPair N N
private abbrev R := encRowInput
private abbrev P := encPair (encPair N N) G

private theorem double_wire_poly : ComputableInPolyTime doubleWire W W := by
  let key := fst K N
  exact ((binary_mul' (const 2) key.fst').prod (binary_mul' (const 2) key.snd')).prod (snd K N)

private theorem weighted_row_global_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Network => weightedRowGlobal p.1.1 p.1.2 p.2) P G := by
  let q := snd (encPair N N) G
  let d := q.fst'
  let w := q.snd'
  let b := (fst (encPair N N) G).fst'
  let k := (fst (encPair N N) G).snd'
  let n := (length_list_binary D).comp d
  let anchor₀ := (const (encOut := N) 0).prod (binary_mul' b (binary_add' k (const 1)))
  let anchor₁ := (const (encOut := N) 1).prod (binary_mul' b (binary_add' (binary_sub' n k) (const 1)))
  let row := snd P D
  let value := binary_mul' (const 2) row.fst'
  let weight := b.comp (fst P D)
  let leaves := mapWithInput (f := fun p row => scaledLeaf p.1.1 row) d (value.prod weight)
  let ds := cons' anchor₀ (cons' anchor₁ leaves)
  let left := ((const (encOut := N) 0).prod value).prod weight
  let right := ((const (encOut := N) 1).prod value).prod weight
  let twins := flatMapWithInput (f := fun p row => twinWires p.1.1 row) d
    (cons' left (cons' right (const [])))
  exact ds.prod (listAppend' ((map double_wire_poly).comp w) twins)

private theorem unit_rows_poly {α : Type} (A : α ↪ List Bool) :
    ComputableInPolyTime (fun p : Nat × List (α × Nat) => unitRows p.1 p.2)
      (encPair U (encList (encPair A N))) (encList (encPair A N)) := by
  let row := encPair A N
  let ls := encList row
  let E := encPair U ls
  let env := fst E row
  let cap := env.fst'
  let item := snd E row
  let count := binary_to_unary_bounded (binary_min' item.snd' (unary_to_binary.comp cap)) cap
    (fun p => Nat.min_le_right _ p.1.1)
  let expanded := replicate count (item.fst'.prod (const (encOut := N) 1))
  exact flatMapWithInput (f := fun p d => List.replicate (min d.2 p.1) (d.1,1)) (snd U ls) expanded

private theorem unit_network_poly :
    ComputableInPolyTime (fun p : Nat × Network => unitNetwork p.1 p.2) (encPair U G) G := by
  let cap := fst U G
  let raw := snd U G
  exact ((unit_rows_poly N).comp (cap.prod raw.fst')).prod ((unit_rows_poly K).comp (cap.prod raw.snd'))

private theorem row_global_cap_poly : ComputableInPolyTime rowGlobalCap U U := by
  let n := id' (encIn := U)
  let left := unary_add' (unary_mul' (unary_mul' (const 2) n) n) (const 1)
  exact unary_mul' left (unary_add' n (const 1))

theorem row_global_unit_poly : ComputableInPolyTime rowGlobalUnit R G := by
  let q := fst G K
  let k := (snd G K).fst'
  let t := (snd G K).snd'
  let n := (length_list D).comp q.fst'
  let bound := row_global_cap_poly.comp n
  let b := binary_add' t (const 1)
  let mixed := weighted_row_global_poly.comp ((b.prod k).prod q)
  let run := unit_network_poly.comp (bound.prod mixed)
  exact ((binary_le' k (unary_to_binary.comp n)).ite run (const ([],[]))).of_enc_eq (fun p => by
    simp [rowGlobalUnit])

theorem clique_global_unit_poly : ComputableInPolyTime cliqueGlobalUnit encCliqueInstance G :=
  row_global_unit_poly.comp clique_row_query_poly

def UnitGlobalViolation : Set Network := {q | UnitData q ∧ ∃ s : Nat → Bool, violates q s}

theorem unit_global_violation_hard : NPHard G UnitGlobalViolation :=
  Clique_npHard.trans ⟨cliqueGlobalUnit,clique_global_unit_poly,fun x => by
    change x ∈ Clique ↔ UnitData (cliqueGlobalUnit x) ∧ _
    rw [clique_global_unit_exact]
    exact (and_iff_right (clique_global_unit x)).symm⟩

#print axioms row_global_unit_poly
#print axioms clique_global_unit_poly
#print axioms unit_global_violation_hard

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand
