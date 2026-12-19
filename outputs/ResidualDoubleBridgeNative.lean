import ResidualDoubleBridge

/-! A native fixed point for both coverage scans and the balanced pivot search. -/
namespace CanonicalResidual.CoverageJoin

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Turing.MultiTapeTM
open ComputableInPolyTime

private def secondRow : Clause Nat := [(4,true),(5,true),(7,true)]

def nativeDouble (f : CNF Nat) : CNF Nat := native f ++ [secondRow]

theorem nativeDouble_poly : ComputableInPolyTime nativeDouble encCNF encCNF :=
  listAppend' native_poly (const ([secondRow] : CNF Nat))

theorem nativeDouble_encode (f : CNF Nat) :
    encode (nativeDouble f) = double (SplitSigns.split (encode (SupportBlindReduction.reduceThreeSAT f))) := by
  have row : encode ([secondRow] : CNF Nat) = {bridgeTwo} := by decide
  rw [nativeDouble,encode_append,native_encode,row,double]

theorem nativeDouble_sat (f : CNF Nat) : (nativeDouble f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode,nativeDouble_encode,double_sat,sat_encode,SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨SupportBlindReduction.reduceThreeSAT_shape f,yes⟩,And.right⟩

theorem nativeDouble_preprocess (f : CNF Nat) :
    encode (Obligation.preprocess (nativeDouble f)) = encode (nativeDouble f) := by
  let clean := Obligation.cleanRows (nativeDouble f)
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  have cleanShape : Obligation.keyOf clean = double (SplitSigns.split seed) :=
    (Obligation.key_cleanRows _).trans (nativeDouble_encode f)
  have roots : 7 ≤ (Obligation.sourceRoots seed).card :=
    (normalized_seven f).trans (Obligation.sourceRoots_count seed)
  have included : joined (SplitSigns.split seed) ⊆ Obligation.keyOf clean := by
    rw [cleanShape]
    exact Finset.subset_union_left
  have sameNames := (congrArg vars cleanShape).trans (vars_double seed)
  have inert := joined_log_fixed_of_subset seed clean included sameNames roots
  unfold Obligation.preprocess
  change encode (Obligation.reduce (Obligation.logCap clean) (vars (Obligation.keyOf clean)).card clean) = _
  cases sz : (vars (Obligation.keyOf clean)).card <;>
    simpa only [Obligation.reduce,inert] using SplitSigns.encode_clean (nativeDouble f)

def StructuralFixed (f : CNF Nat) : Prop :=
  PreparedConnectedSkip f ∧ BalancedComponents.choose (encode f) = none

theorem double_fixed (f : CNF Nat) : StructuralFixed (nativeDouble f) := by
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  have width : ∀ c ∈ nativeDouble f, c.length ≤ 3 := by
    intro c hc
    rcases List.mem_append.mp hc with old | added
    · exact (native_skip f).1 c old
    · obtain rfl := List.mem_singleton.mp added
      exact le_rfl
  obtain ⟨skip,signed⟩ := double_masks seed
  refine ⟨⟨⟨width,?_,?_,?_⟩,nativeDouble_preprocess f⟩,?_⟩
  · rw [nativeDouble_encode]; exact double_component seed
  · rw [nativeDouble_encode]; exact skip
  · rw [nativeDouble_encode]; exact signed
  · rw [nativeDouble_encode]; exact double_no_balanced seed

theorem structuralFixed_npHard : NPHard encCNF {f | StructuralFixed f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨nativeDouble,nativeDouble_poly,fun f =>
    ⟨fun yes => ⟨double_fixed f,(nativeDouble_sat f).mpr yes⟩,fun m => (nativeDouble_sat f).mp m.2⟩⟩

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.structuralFixed_npHard
