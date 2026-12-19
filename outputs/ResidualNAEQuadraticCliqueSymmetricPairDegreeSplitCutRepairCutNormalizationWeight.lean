import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCutRowAggregation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.RowAggregation

open ZeroDemand

set_option maxHeartbeats 2400000

private def rowTotal {α : Type} (xs : List (α × Nat)) : Nat := (xs.map Prod.snd).sum

private theorem filter_total_le {α : Type} (xs : List (α × Nat)) (f : (α × Nat) → Bool) :
    rowTotal (xs.filter f) ≤ rowTotal xs :=
  List.Sublist.sum_le_sum ((List.filter_sublist ..).map _) (fun _ _ => Nat.zero_le _)

private theorem partition_total {α : Type} (xs : List (α × Nat)) (f : (α × Nat) → Bool) :
    rowTotal (xs.filter f)+rowTotal (xs.filter fun x => !f x) = rowTotal xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    cases h : f d <;> simp only [rowTotal,List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.sum_cons] at ih ⊢ <;> omega

private theorem double_total {α : Type} (xs : List (α × Nat)) :
    rowTotal (xs.map doubleWeight) = 2*rowTotal xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    simp only [rowTotal,List.map_cons,List.sum_cons,doubleWeight] at ih ⊢
    rw [ih,Nat.mul_add]

private theorem packet_weight (ds : Demands) (center : Nat) (fit : ds.length ≤ 3) :
    (paddedPacket center ds).1.2+(paddedPacket center ds).2.1.2+(paddedPacket center ds).2.2.2 =
      rowTotal ds := by
  cases ds with
  | nil => rfl
  | cons a ds =>
    cases ds with
    | nil => simp [paddedPacket,rowTotal]
    | cons b ds =>
      cases ds with
      | nil => simp [paddedPacket,rowTotal]
      | cons c ds =>
        have empty : ds = [] := by
          cases ds with
          | nil => rfl
          | cons d ds => simp at fit; omega
        subst ds
        simp [paddedPacket,rowTotal,Nat.add_assoc]

private theorem tri_total (p : StarPacket) :
    rowTotal (triangleWires p) ≤ p.1.2+p.2.1.2+p.2.2.2 := by
  obtain ⟨one,two,three⟩ := clipped_triangle p.1.2 p.2.1.2 p.2.2.2
  have a := min_le_left p.1.2 (p.2.1.2+p.2.2.2)
  have b := min_le_left p.2.1.2 (p.1.2+p.2.2.2)
  have c := min_le_left p.2.2.2 (p.1.2+p.2.1.2)
  simp only [rowTotal,triangleWires,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,triAB,triAC,triBC,clipped] at *
  omega

private theorem center_rows_total (q : Network) (center : Nat) :
    rowTotal (centerRows center q)+rowTotal (residual center q).2 = rowTotal q.2 := by
  have eq := partition_total q.2 (ZeroDemand.touches center)
  have moved : rowTotal (centerRows center q) = rowTotal (q.2.filter (ZeroDemand.touches center)) := by
    simp only [rowTotal,centerRows,List.map_map,Function.comp_def,neighbor]
  rw [moved]
  exact eq

private theorem clean_weight_le (q : Network) : totalWeight (cleanNetwork q) ≤ totalWeight q :=
  Nat.add_le_add_left (filter_total_le q.2 _) _

theorem triangle_step_total {q out : Network} {center : Nat} (hit : eliminateClean center q = some out) :
    totalWeight out ≤ 2*totalWeight q := by
  obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have check : ZeroDemand.eligible center q = true := by
    cases eq : ZeroDemand.eligible center q
    · simp [ZeroDemand.eliminate,eq] at found
    · rfl
  have fit := ((ZeroDemand.eligible_exact center q).mp check).2.1
  let p := paddedPacket center (centerRows center q)
  have eq : triangleNetwork (residual center q) p = raw := by
    simpa [ZeroDemand.eliminate,check,p] using found
  have step := clean_weight_le raw
  rw [← eq] at step ⊢
  apply step.trans
  unfold totalWeight triangleNetwork
  rw [List.map_append,List.sum_append]
  change rowTotal ((residual center q).1.map doubleWeight)+
    (rowTotal ((residual center q).2.map doubleWeight)+rowTotal (triangleWires p)) ≤
      2*(rowTotal q.1+rowTotal q.2)
  rw [double_total,double_total]
  have close := tri_total p
  change rowTotal (triangleWires p) ≤ (p.1.2+p.2.1.2+p.2.2.2) at close
  rw [show p.1.2+p.2.1.2+p.2.2.2 = rowTotal (centerRows center q) from packet_weight _ _ fit] at close
  have combine := center_rows_total q center
  change 2*rowTotal q.1+(2*rowTotal (residual center q).2+rowTotal (triangleWires p)) ≤ 2*(rowTotal q.1+rowTotal q.2)
  omega

theorem dominant_step_total {q out : Network} {center anchor : Nat} (hit : DominantCut.attempt q center anchor = some out) :
    totalWeight out ≤ totalWeight q := by
  obtain ⟨_,rfl⟩ := DominantCut.attempt_success hit
  have d : rowTotal (DominantCut.contractNetwork center anchor q).1 = rowTotal q.1 := by
    simp only [rowTotal,DominantCut.contractNetwork,List.map_map,Function.comp_def]
  have w : rowTotal (q.2.map (DominantCut.wireMove center anchor)) = rowTotal q.2 := by
    simp only [rowTotal,List.map_map,Function.comp_def,DominantCut.wireMove]
  unfold totalWeight
  change rowTotal (DominantCut.contractNetwork center anchor q).1+
    rowTotal ((q.2.map (DominantCut.wireMove center anchor)).filter DominantCut.active) ≤
      rowTotal q.1+rowTotal q.2
  rw [d]
  exact Nat.add_le_add_left ((filter_total_le _ _).trans_eq w) _

theorem total_bounds_weights (q : Network) : BoundedWeights q (totalWeight q) := by
  constructor
  · intro d hd
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hd)).trans (Nat.le_add_right _ _)
  · intro w hw
    exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hw)).trans (Nat.le_add_left _ _)

#print axioms triangle_step_total
#print axioms dominant_step_total
#print axioms total_bounds_weights

end RowAggregation
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
