import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroCoreGate
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetChain
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickBadGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPartialDenseGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmUnitGraphEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def integratedHeadResults (rs : Ramps) (d : Nat×Int) (bs : Charges) : List (Option Bool) :=
  [monotoneHeadCheck rs d bs,multiOffsetHead rs d bs,parallelHeadCheck rs d bs,
    unitParallelHeadCheck rs d bs,enhancedLatticeHeadCheck rs d bs,
    thickParallelHeadCheck rs d bs,thickBadHeadCheck rs d bs]

def integratedHeadCheck (rs : Ramps) (d : Nat×Int) (bs : Charges) : Option Bool :=
  firstHeadDecision (integratedHeadResults rs d bs)

theorem integrated_head_result_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (mem : some o∈integratedHeadResults rs d bs) :
    o=true↔HeadFits rs d bs := by
  simp only [integratedHeadResults,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h | h | h | h | h | h | h
  · exact monotone_head_check_exact unique h.symm
  · exact multi_offset_head_exact unique h.symm
  · exact parallel_head_check_exact unique h.symm
  · exact unit_parallel_head_check_exact unique h.symm
  · exact enhanced_lattice_head_check_exact unique h.symm
  · exact thick_parallel_head_check_exact unique h.symm
  · exact thick_bad_head_check_exact unique h.symm

theorem integrated_head_check_exact {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : integratedHeadCheck rs d bs=some o) :
    o=true↔HeadFits rs d bs :=
  integrated_head_result_exact unique (first_head_decision_mem hit)

theorem integrated_head_check_complete {rs : Ramps} {d : Nat×Int} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (mem : some o∈integratedHeadResults rs d bs) :
    integratedHeadCheck rs d bs=some o := by
  obtain ⟨a,hit⟩ := first_head_decision_some mem
  have p := integrated_head_check_exact unique hit
  have q := integrated_head_result_exact unique mem
  have eq : a=o := by cases a <;> cases o <;> simp_all
  change integratedHeadCheck rs d bs=some a at hit
  rwa [eq] at hit

def integratedChainResults (rs : Ramps) (bs : Charges) : List (Option Bool) :=
  (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs).map
    (fun p=>integratedHeadCheck rs p.1 p.2)

def integratedChainCheck (rs : Ramps) (bs : Charges) : Option Bool :=
  mergeDecisions (integratedChainResults rs bs)

theorem integrated_chain_results_cons (rs : Ramps) (d : Nat×Int) (bs : Charges) :
    integratedChainResults rs (d::bs)=integratedHeadCheck rs d bs::integratedChainResults rs bs := by
  have step : CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (d::bs) =
      (d,bs)::CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs := by
    simp only [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,List.zipIdx_cons',List.map_cons,
      List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
    rfl
  simp [integratedChainResults,step]

theorem integrated_chain_all_true {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (all : ∀ p∈integratedChainResults rs bs,p=some true) : ChainFits rs bs := by
  induction bs with
  | nil => trivial
  | cons d bs ih =>
    have nd := (List.nodup_cons.mp unique).2
    simp only [integrated_chain_results_cons,List.mem_cons,forall_eq_or_imp] at all
    exact ⟨(integrated_head_check_exact nd all.1).mp rfl,ih nd all.2⟩

theorem integrated_chain_no_false {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (fit : ChainFits rs bs) : some false∉integratedChainResults rs bs := by
  induction bs with
  | nil => simp [integratedChainResults,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails]
  | cons d bs ih =>
    have nd := (List.nodup_cons.mp unique).2
    rw [integrated_chain_results_cons]
    intro mem
    rcases List.mem_cons.mp mem with h | h
    · have impossible := (integrated_head_check_exact nd h.symm).mpr fit.1
      contradiction
    · exact ih nd fit.2 h

theorem integrated_chain_check_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : integratedChainCheck rs bs=some o) :
    o=true↔SampleFits rs bs := by
  rw [← chain_fit_exact rs bs unique]
  cases o with
  | true =>
    exact ⟨fun _=>integrated_chain_all_true unique (merged_decisions_true hit),fun _=>rfl⟩
  | false =>
    constructor
    · intro h
      contradiction
    · intro fit
      exfalso
      exact integrated_chain_no_false unique fit (merged_decisions_false hit)

theorem integrated_chain_from_offset {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (passed : offsetChainPass rs bs=true) :
    integratedChainCheck rs bs=some true := by
  have all : ∀ p∈integratedChainResults rs bs,p=some true := by
    induction bs with
    | nil => simp [integratedChainResults,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails]
    | cons d bs ih =>
      have nd := (List.nodup_cons.mp unique).2
      rw [offset_chain_cons,Bool.and_eq_true] at passed
      have old : multiOffsetHead rs d bs=some true := beq_iff_eq.mp passed.1
      have oldMem : some true∈integratedHeadResults rs d bs := by simp [integratedHeadResults,old]
      have head := integrated_head_check_complete nd oldMem
      rw [integrated_chain_results_cons]
      intro p mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact head
      · exact ih nd passed.2 p mem
  have yes : (integratedChainResults rs bs).all (fun p=>p==some true)=true := by
    exact List.all_eq_true.mpr (fun p mem=>by rw [all p mem]; decide)
  have no : (integratedChainResults rs bs).any (fun p=>p==some false)=false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨p,mem,eq⟩ := List.any_eq_true.mp hit
    rw [all p mem] at eq
    contradiction
  simp [integratedChainCheck,mergeDecisions,yes,no]

def integratedSampleCheck (rs : Ramps) (bs : Charges) : Option Bool :=
  if zeroCoreGate rs bs then
    firstHeadDecision [integratedChainCheck rs (coreBlock rs bs),integratedChainCheck rs bs]
  else some false

theorem integrated_sample_check_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : integratedSampleCheck rs bs=some o) :
    o=true↔SampleFits rs bs := by
  have gate := zero_core_gate_exact (rs:=rs) unique
  by_cases passed : zeroCoreGate rs bs=true
  · have eq : firstHeadDecision [integratedChainCheck rs (coreBlock rs bs),integratedChainCheck rs bs]=some o := by
      simpa [integratedSampleCheck,passed] using hit
    have mem := first_head_decision_mem eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h | h
    · have check := integrated_chain_check_exact (core_block_labels_nodup (rs:=rs) unique) h.symm
      exact check.trans ⟨fun fit=>gate.mpr ⟨passed,fit⟩,fun fit=>(gate.mp fit).2⟩
    · exact integrated_chain_check_exact unique h.symm
  · have eq : false=o := by simpa [integratedSampleCheck,passed] using hit
    rw [← eq]
    exact ⟨fun h=>by contradiction,fun fit=>False.elim (passed (gate.mp fit).1)⟩

theorem integrated_sample_from_offset {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (passed : offsetChainPass rs bs=true) : integratedSampleCheck rs bs=some true := by
  have fit := offset_chain_pass_sound unique passed
  have gate := (zero_core_gate_exact unique).mp fit
  have chain := integrated_chain_from_offset unique passed
  have mem : some true∈[integratedChainCheck rs (coreBlock rs bs),integratedChainCheck rs bs] := by simp [chain]
  obtain ⟨o,hit⟩ := first_head_decision_some mem
  have eq : integratedSampleCheck rs bs=some o := by simpa [integratedSampleCheck,gate.1] using hit
  have yes := (integrated_sample_check_exact unique eq).mpr fit
  simpa [yes] using eq

#print axioms integrated_head_check_exact
#print axioms integrated_chain_check_exact
#print axioms integrated_sample_check_exact
#print axioms integrated_sample_from_offset

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
