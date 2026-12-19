import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairHybridCutNormalization
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCutRowAggregationNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangleIterationNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.Hybrid

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime RowAggregation

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev G := encNetwork
private abbrev K := encKey
private abbrev Ks := encList K

private theorem all_pairs_poly :
    ComputableInPolyTime (fun xs : List Nat => xs.flatMap fun a => xs.map (a, ·)) Ns Ks := by
  let R := encPair Ns N
  let env := fst R N
  let row := mapWithInput (f := fun (p : List Nat × Nat) b => (p.2,b)) (fst Ns N) (env.snd'.prod (snd R N))
  exact flatMapWithInput (f := fun (xs : List Nat) a => xs.map (a, ·)) id' row

private theorem first_bond_poly : ComputableInPolyTime firstBond G (encOption K) :=
  findWithInput (test := fun (q : Network) (p : Nat × Nat) => DominantCut.gate q p.1 p.2)
    (all_pairs_poly.comp network_names_poly) DominantCut.gate_poly

private theorem triangle_try_poly :
    ComputableInPolyTime (fun p : Network × Nat => ZeroDemand.eliminateClean p.2 p.1) (encPair G N) (encOption G) :=
  ZeroDemand.eliminate_clean_poly.comp ((snd G N).prod (fst G N))

private theorem triangle_first_poly : ComputableInPolyTime ZeroDemand.nextCenter G (encOption N) :=
  findWithInput (test := fun (q : Network) v => (ZeroDemand.eliminateClean v q).isSome)
    network_names_poly (optionIsSome triangle_try_poly)

private theorem next_poly : ComputableInPolyTime next G (encOption G) := by
  let dom := optionMapWithInput (f := fun (_ : Network × (Nat × Nat)) q => compact q) DominantCut.attempt_poly
    (compact_poly.comp (snd (encPair G K) G))
  let tri := optionMapWithInput (f := fun (_ : Network × Nat) q => compact q) triangle_try_poly
    (compact_poly.comp (snd (encPair G N) G))
  let after := optionElimWithInput
    (body := fun (q : Network) v => (ZeroDemand.eliminateClean v q).map compact)
    triangle_first_poly (const none) tri
  exact (optionElimWithInput (body := fun (q : Network) p => (DominantCut.attempt q p.1 p.2).map compact)
    first_bond_poly after dom).of_enc_eq (fun q => by
      unfold next
      cases firstBond q <;> cases ZeroDemand.nextCenter q <;> rfl)

theorem advance_poly : ComputableInPolyTime advance G G := optionGetDWithInput next_poly id'

private theorem sum_pow_bound (a b : Nat) : 2^a+2^b ≤ 2^(a+b+1) := by
  have x := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.le_add_right a b)
  have y := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (Nat.le_add_left b a)
  rw [pow_succ',two_mul]
  omega

private theorem list_total_bound {α : Type} (A : α ↪ List Bool) (rows : List (α × Nat)) :
    (rows.map Prod.snd).sum ≤ 2^(encList (encPair A N) rows).length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    have length := length_le_encPair_right A N r
    have size : r.2.size ≤ (encPair A N r).length := by
      simpa only [length_encNat_eq_size] using length
    have first := (Nat.lt_size_self r.2).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) size)
    simp only [List.map_cons,List.sum_cons,encList_cons,List.length_append,length_frame]
    apply (Nat.add_le_add first ih).trans
    apply (sum_pow_bound _ _).trans
    exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega)

theorem input_total_bound (q : Network) : totalWeight q ≤ 2^(G q).length := by
  have d := list_total_bound N q.1
  have w := list_total_bound K q.2
  unfold totalWeight
  apply (Nat.add_le_add d w).trans
  apply (sum_pow_bound _ _).trans
  rw [length_encPair]
  apply Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
  change (encDemands q.1).length+(encWires q.2).length+1 ≤
    2*(encDemands q.1).length+1+(encWires q.2).length
  omega

theorem normalize_poly : ComputableInPolyTime normalize G G := by
  let count := (length_list N).comp network_names_poly
  have a : PolyBounded (fun q : Network => (G q).length) (fun q => 12*(G q).length) :=
    (PolyBounded.const 12).mul PolyBounded.self
  have b : PolyBounded (fun q : Network => (G q).length) (fun q => 20*(G q).length+11) :=
    ((PolyBounded.const 20).mul PolyBounded.self).add (PolyBounded.const 11)
  exact iterate count compact_poly advance_poly ((a.mul b).add (.const 1)) (fun q i hi => by
    let out := advance^[i] (compact q)
    have valid := iterate_bound q i
    have weight := total_bounds_weights out
    have upper : totalWeight out ≤ 2^i*2^(G q).length := valid.total_le.trans
      (Nat.mul_le_mul_left _ (input_total_bound q))
    have fit : ZeroDemand.BoundedWeights out (2^i*2^(G q).length) :=
      ⟨fun d hd => (weight.1 d hd).trans upper,fun w hw => (weight.2 w hw).trans upper⟩
    exact ZeroDemand.encoded_state_bound_le valid.names_subset valid.demand_le valid.wire_le fit hi)

private def repeated : Network :=
  ([(1,2),(2,2),(3,2)],[((0,1),1),((1,0),1),((0,2),2),((0,3),2)])

private def balanced : Network :=
  ([(1,2),(2,2),(3,2),(4,2)],[((0,1),1),((0,2),1),((0,3),1),((0,4),1)])

theorem hybrid_controls :
    next (normalize repeated) = none ∧ (names (normalize repeated)).length < (names repeated).length ∧
    next (compact balanced) = none := by decide

#print axioms input_total_bound
#print axioms normalize_poly
#print axioms hybrid_controls

end Hybrid
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
