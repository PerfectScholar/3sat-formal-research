import ResidualTripleBridge

/-! The two-name and single-name budget exhaustion survives a native reduction. -/
namespace CanonicalResidual.CoverageJoin

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Turing.MultiTapeTM
open ComputableInPolyTime

private def tripleFootprint : Finset Nat := {0,1,3,4,5,7,6,9,11}

private theorem triple_scoped (g : Key) :
    CoverageMask.Scoped (triple g) ((vars g).map even) ((vars g).map odd) tripleFootprint := by
  intro r hr
  change r ∈ (joined g ∪ {bridgeTwo}) ∪ {bridgeThree} at hr
  rcases Finset.mem_union.mp hr with earlier | third
  · rcases Finset.mem_union.mp earlier with joinedRow | second
    · rcases scoped_joined g r joinedRow with l | r | cross
      · exact Or.inl l
      · exact Or.inr (Or.inl r)
      · exact Or.inr (Or.inr (cross.trans (by decide : ({0,1,3} : Finset Nat) ⊆ tripleFootprint)))
    · obtain rfl := Finset.mem_singleton.mp second
      exact Or.inr (Or.inr (by decide))
  · obtain rfl := Finset.mem_singleton.mp third
    exact Or.inr (Or.inr (by decide))

private theorem triple_log (n : Nat) (large : 18 ≤ n) : 2*n+1 < 2^(n-11) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 18+k.succ-11 = (18+k-11)+1 by omega,pow_succ]
    omega

theorem triple_masks (f : Key) :
    let full := triple (SplitSigns.split f)
    (∀ p ∈ TailCoverage.pairs full, TailCoverage.query (TailCoverage.cap full) full p = none) ∧
      ∀ s, SignedPlan.edges full s = ∅ := by
  let g := SplitSigns.split f
  let full := triple g
  have same := (vars_triple f).trans (vars_double f)
  have zero : 0 ∈ vars g := split_live f (by decide)
  have one : 1 ∈ vars g := split_live f (by decide)
  have union : vars full = (vars g).map even ∪ (vars g).map odd :=
    same.trans (vars_joined g zero one)
  have bound : 2^TailCoverage.cap full ≤ 2*(vars g).card+1 := by
    rw [TailCoverage.cap,same,vars_joined_card g zero one]
    exact Nat.log2_self_le (by omega)
  have log : TailCoverage.cap full + 11 < (vars g).card := by
    have strict := triple_log (vars g).card (SplitSigns.large f)
    by_contra failed
    have large : (vars g).card-11 ≤ TailCoverage.cap full := by omega
    have cont := Nat.pow_le_pow_right (by decide : 0 < 2) large
    omega
  have footprintSize : tripleFootprint.card = 9 := by decide
  have left : TailCoverage.cap full + tripleFootprint.card + 2 < (vars full ∩ (vars g).map even).card := by
    rw [Finset.inter_eq_right.mpr (by rw [union]; exact Finset.subset_union_left),Finset.card_map]
    omega
  have right : TailCoverage.cap full + tripleFootprint.card + 2 < (vars full ∩ (vars g).map odd).card := by
    rw [Finset.inter_eq_right.mpr (by rw [union]; exact Finset.subset_union_right),Finset.card_map]
    omega
  constructor
  · intro p present
    exact CoverageMask.skip full p _ _ _ (even_odd_disjoint g) (triple_scoped g) union.le
      (Finset.mem_product.mp (Finset.mem_filter.mp present).1).1 left right
  · exact CoverageMask.no_signed _ _ _ _ (even_odd_disjoint g) (triple_scoped g) union.le left right

private def thirdRow : Clause Nat := [(6,true),(9,true),(11,true)]

def nativeTriple (f : CNF Nat) : CNF Nat := nativeDouble f ++ [thirdRow]

theorem nativeTriple_poly : ComputableInPolyTime nativeTriple encCNF encCNF :=
  listAppend' nativeDouble_poly (const ([thirdRow] : CNF Nat))

theorem nativeTriple_encode (f : CNF Nat) :
    encode (nativeTriple f) = triple (SplitSigns.split (encode (SupportBlindReduction.reduceThreeSAT f))) := by
  have row : encode ([thirdRow] : CNF Nat) = {bridgeThree} := by decide
  rw [nativeTriple,encode_append,nativeDouble_encode,row,triple]

theorem nativeTriple_sat (f : CNF Nat) : (nativeTriple f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode,nativeTriple_encode,triple_sat,sat_encode,SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨SupportBlindReduction.reduceThreeSAT_shape f,yes⟩,And.right⟩

theorem nativeTriple_preprocess (f : CNF Nat) :
    encode (Obligation.preprocess (nativeTriple f)) = encode (nativeTriple f) := by
  let clean := Obligation.cleanRows (nativeTriple f)
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  have cleanShape : Obligation.keyOf clean = triple (SplitSigns.split seed) :=
    (Obligation.key_cleanRows _).trans (nativeTriple_encode f)
  have roots : 7 ≤ (Obligation.sourceRoots seed).card :=
    (normalized_seven f).trans (Obligation.sourceRoots_count seed)
  have included : joined (SplitSigns.split seed) ⊆ Obligation.keyOf clean := by
    rw [cleanShape]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have sameNames := ((congrArg vars cleanShape).trans (vars_triple seed)).trans (vars_double seed)
  have inert := joined_log_fixed_of_subset seed clean included sameNames roots
  unfold Obligation.preprocess
  change encode (Obligation.reduce (Obligation.logCap clean) (vars (Obligation.keyOf clean)).card clean) = _
  cases sz : (vars (Obligation.keyOf clean)).card <;>
    simpa only [Obligation.reduce,inert] using SplitSigns.encode_clean (nativeTriple f)

def BatchFixed (f : CNF Nat) : Prop := StructuralFixed f ∧ BatchSeparators.choose (encode f) 2 = none

theorem triple_fixed (f : CNF Nat) : BatchFixed (nativeTriple f) := by
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  have width : ∀ c ∈ nativeTriple f, c.length ≤ 3 := by
    intro c hc
    rcases List.mem_append.mp hc with old | added
    · exact (double_fixed f).1.1.1 c old
    · obtain rfl := List.mem_singleton.mp added
      exact le_rfl
  obtain ⟨skip,signed⟩ := triple_masks seed
  refine ⟨⟨⟨⟨width,?_,?_,?_⟩,nativeTriple_preprocess f⟩,?_⟩,?_⟩
  · rw [nativeTriple_encode]; exact triple_component seed
  · rw [nativeTriple_encode]; exact skip
  · rw [nativeTriple_encode]; exact signed
  · rw [nativeTriple_encode]; exact triple_no_single seed
  · rw [nativeTriple_encode]; exact triple_no_batch seed

theorem batchFixed_npHard : NPHard encCNF {f | BatchFixed f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨nativeTriple,nativeTriple_poly,fun f =>
    ⟨fun yes => ⟨triple_fixed f,(nativeTriple_sat f).mpr yes⟩,fun m => (nativeTriple_sat f).mp m.2⟩⟩

theorem native_triple_batch_found (f : CNF Nat) :
    (BatchSeparators.choose (encode (Obligation.preprocess (nativeTriple f))) 3).isSome := by
  rw [nativeTriple_preprocess,nativeTriple_encode]
  exact triple_batch_found _

end CanonicalResidual.CoverageJoin

#print axioms CanonicalResidual.CoverageJoin.triple_masks
#print axioms CanonicalResidual.CoverageJoin.batchFixed_npHard
#print axioms CanonicalResidual.CoverageJoin.native_triple_batch_found
