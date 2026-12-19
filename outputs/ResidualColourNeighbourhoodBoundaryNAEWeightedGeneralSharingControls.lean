import ResidualColourNeighbourhoodBoundaryNAEWeightedGeneralSharing
import ResidualColourNeighbourhoodBoundaryNAEWeightedBoundedPivotClosureControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Sharing

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def repeatedRow : WeightedRow := ([(0,false),(1,false)],1)

private theorem repeated_canonical_row : canonicalRow repeatedRow=[repeatedRow] := by decide +kernel
private theorem repeated_aligned : aligned repeatedRow=repeatedRow := by decide +kernel

private theorem canonical_replicate (n : Nat) :
    canonical (List.replicate n repeatedRow)=List.replicate n repeatedRow := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change canonicalRow repeatedRow++canonical (List.replicate n repeatedRow)=_
    rw [repeated_canonical_row,ih]
    rfl

private theorem dedup_replicate_succ (r : Row) (n : Nat) : (List.replicate (n+1) r).dedup=[r] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.dedup_cons_of_mem (by simp),ih]

private theorem gather_repeated (n : Nat) :
    gather (List.replicate n repeatedRow) repeatedRow.1=(repeatedRow.1,(n:Int)) := by
  have same : byKey (List.replicate n repeatedRow) repeatedRow.1=List.replicate n repeatedRow := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change (List.filter (fun r : WeightedRow=>r.1==repeatedRow.1) (repeatedRow::List.replicate n repeatedRow))=_
      rw [List.filter_cons]
      simp only [beq_self_eq_true,ite_true]
      exact congrArg (repeatedRow::·) ih
  unfold gather
  rw [same]
  simp [List.map_replicate,repeatedRow,List.sum_replicate]

theorem repeated_compacts_to_one (n : Nat) :
    compact (List.replicate (n+1) repeatedRow)=[(repeatedRow.1,((n+1:Nat):Int))] := by
  rw [compact,canonical_replicate,List.map_replicate,repeated_aligned]
  unfold merge
  rw [List.map_replicate,dedup_replicate_succ,List.map_cons,List.map_nil,gather_repeated]
  simp [pruneZero]
  omega

theorem repeated_uncompressed_expansion (n : Nat) :
    (packets (orientedArms (List.replicate n repeatedRow) 0)).length=2^n := by
  have hit : hits (List.replicate n repeatedRow) 0=List.replicate n repeatedRow := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change (List.filter (fun r : WeightedRow=>carries 0 r.1) (repeatedRow::List.replicate n repeatedRow))=_
      rw [List.filter_cons]
      have e : carries 0 repeatedRow.1=true := by decide +kernel
      simp only [e,ite_true]
      exact congrArg (repeatedRow::·) ih
  unfold orientedArms
  rw [hit,List.map_replicate]
  have single : (orient 0 repeatedRow).1.length=1 := by decide +kernel
  have h := singleton_packet_count (List.replicate n (orient 0 repeatedRow))
    (fun r rm=>by obtain ⟨_,rfl⟩ := List.mem_replicate.mp rm; exact single)
  simpa using h

theorem repeated_projection_saving (n : Nat) :
    (packets (orientedArms (List.replicate (n+1) repeatedRow) 0)).length=2^(n+1) ∧
      degree (compact (List.replicate (n+1) repeatedRow)) 0=1 := by
  refine ⟨repeated_uncompressed_expansion _,?_⟩
  rw [repeated_compacts_to_one]
  rfl

theorem previous_four_no_quotient :
    degree (Bounded.core 3 Bounded.fourNo) 1=4 ∧
    degree (compact (Bounded.core 3 Bounded.fourNo)) 1=2 ∧
    solveCompacted 3 Bounded.fourNo 2=some false ∧
    solveCompacted 3 Bounded.fourNo 3=some true := by decide +kernel

theorem previous_four_sat_requires_more :
    solveCompacted 3 Bounded.fourSat 0=none ∧
    solveCompacted 4 Bounded.fourSat 0=some true := by decide +kernel

#print axioms repeated_compacts_to_one
#print axioms repeated_projection_saving
#print axioms previous_four_no_quotient
#print axioms previous_four_sat_requires_more

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Sharing

