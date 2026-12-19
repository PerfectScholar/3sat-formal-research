import ResidualSplitNative
import ResidualSplitProjection

/-! The new split-sign phase is reached at the ordinary solver entry point. -/
namespace CanonicalResidual.SplitSigns

open Cslib.Complexity Cslib.Logic.PL Finset Phase

theorem encode_clean (f : CNF Nat) : encode (Obligation.cleanRows f) = encode f := by
  ext row
  simp only [Obligation.cleanRows,encode,Finset.mem_image,Finset.mem_filter,List.mem_toFinset,
    List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,⟨used,_⟩,same⟩,clean⟩
    exact ⟨⟨r,used,same⟩,clean⟩
  · rintro ⟨⟨r,used,rfl⟩,clean⟩
    exact ⟨⟨r,⟨used,clean⟩,rfl⟩,clean⟩

theorem encode_preprocess_query (f : CNF Nat) :
    encode (Obligation.preprocess (query f)) = encode (query f) := by
  let clean := Obligation.cleanRows (query f)
  have inert : Obligation.findRepair clean (Obligation.logCap clean) = none :=
    (query_fixed 8 (by decide) f).1.2
  unfold Obligation.preprocess
  change encode (Obligation.reduce (Obligation.logCap clean) (vars (Obligation.keyOf clean)).card clean) = _
  cases size : (vars (Obligation.keyOf clean)).card <;>
    simpa only [Obligation.reduce,inert] using encode_clean (query f)

theorem native_offer_split (f : CNF Nat) :
    ∃ out, SignedPlan.offer 8 (encode (Obligation.preprocess (query f))) = some out ∧
      out ⊆ Grids.sourceRows (encode (SupportBlindReduction.reduceThreeSAT f)) ∧
      (Sat out ↔ f ∈ ThreeSAT) := by
  let source := encode (SupportBlindReduction.reduceThreeSAT f)
  let out := candidate 8 (split source) phase
  have accepted : SignedPlan.offer 8 (encode (query f)) = some out :=
    (query_encode f).symm ▸ offer_split source
  refine ⟨out,?_,candidate_subset_source source,
    (SignedPlan.offer_sound accepted).1.trans ((sat_encode _).trans (query_sat f))⟩
  simpa only [encode_preprocess_query] using accepted

end CanonicalResidual.SplitSigns

#print axioms CanonicalResidual.SplitSigns.native_offer_split
