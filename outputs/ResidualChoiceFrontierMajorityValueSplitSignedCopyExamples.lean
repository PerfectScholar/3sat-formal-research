import ResidualChoiceFrontierMajorityValueSplitSignedCopyLayout
import ResidualChoiceFrontierMajorityValueSplitSignedSharingExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies

theorem shared_pair_extends_with_any_swaps (a b : Swaps) :
    Extensible (separate [((0,1,2),a),((0,3,2),b)]) origin :=
  (separate_extension_iff _).mpr sharedPair_faithful

theorem shared_endpoint_never_extends (a b : Swaps) :
    ¬ Extensible (separate [((0,1,2),a),((0,3,4),b)]) origin :=
  fun h => sharedEndpoint_nonfaithful ((separate_extension_iff _).mp h)

def swapOne : Local := ((0,1,2),(0,1,2),(true,false,false))
def stayTwo : Local := ((0,3,4),(0,3,4),(false,false,false))

def switchedFan : Network := [table swapOne,table stayTwo]

private def repairAssignment (n : Nat) : Value := if n = 2 then escape else before

theorem swap_repairs_chosen_model : Projects id (Holds switchedFan) endpointModel := by
  refine ⟨repairAssignment,fun t seen => ?_,fun x => ?_⟩
  · simp only [switchedFan,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> decide
  · by_cases atTwo : x = 2 <;> simp [repairAssignment,endpointModel,atTwo]

theorem swap_loses_constant_model : ¬ Projects id (Holds switchedFan) (fun _ => false) := by
  rintro ⟨a,good,read⟩
  have first := ((table_exact swapOne a).mp (good _ List.mem_cons_self)).2.1
  have second := ((table_exact stayTwo a).mp (good _ (by simp [switchedFan]))).2.1
  change a 0 = switch true (code (decode (a 0)) (decode (a 2))) at first
  change a 0 = switch false (code (decode (a 0)) (decode (a 4))) at second
  change ∀ x,decode (a x) = false at read
  rw [read 0,read 2] at first
  rw [read 0,read 4] at second
  exact (by decide : after ≠ before) (first.symm.trans second)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing.Copies
