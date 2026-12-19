import ResidualColourNeighbourhoodBoundaryNAECappedCutComponents

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open FiveBoundary (Names)
open FourBoundary.Affine (Board)
open TwoTerminal (localRows)

set_option maxRecDepth 22500
set_option maxHeartbeats 7800000

theorem normalize_empty (f : Formula) : FourBoundary.Affine.Joint.normalize ([],f) = ([],f) := by
  apply Prod.ext
  · apply List.length_eq_zero_iff.mp
    exact Nat.eq_zero_of_le_zero (AffineRows.project_length ..)
  · rfl

theorem seed_positive (f : Formula) (shape : f.IsExactThreeDistinct)
    (positive : OneSAT.positiveCheck f = true) : AffineSubsumption.seed ([],f) = ([],f) := by
  have noBinary : ParityClosure.binaryEdges f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e used
    obtain ⟨l,r,listed,_⟩ := ParityClosure.binary_witness used
    have bad := (shape _ listed).1
    simp at bad
  have noPaired := Quotient.Closure.positive_no_edges positive
  simp [AffineSubsumption.seed,ParityClosure.edges,noBinary,noPaired,Quotient.paritySystem]

theorem trim_positive (f : Formula) (positive : OneSAT.positiveCheck f = true) :
    AffineSubsumption.trim ([],f) = ([],f) := by
  have pos := (OneSAT.positiveCheck_iff f).mp positive
  apply Prod.ext
  · rfl
  · change f.filter (fun r => !AffineSubsumption.discharged []
      (AffineSubsumption.report ([],f)) r) = f
    apply List.filter_eq_self.mpr
    intro r used
    have none : AffineSubsumption.discharged [] (AffineSubsumption.report ([],f)) r ≠ true := by
      intro implied
      let zero : Nat → Bool := fun _ => false
      have good := (AffineSubsumption.discharged_exact ([],f) used).mp implied zero (by simp [AffineSystem.Holds])
      obtain ⟨l,listed,bit⟩ := (Clause.eval_eq_true_iff ..).mp good.1
      exact Bool.noConfusion (bit.trans (pos r used l listed))
    simp [none]

private theorem local_empty (f : Formula) : localRows f [] = [] := by
  simp [localRows,TwoTerminal.touches]

theorem wide_stuck {pins : Nat} (f : Formula) (large : 5 ≤ pins) :
    FiveBoundary.wideStep ([],pad pins 8 f) = none := by
  cases h : FiveBoundary.wideStep ([],pad pins 8 f)
  · rfl
  · obtain ⟨ports,_,found⟩ := FiveBoundary.wideStep_cases h
    rw [normalize_empty] at found
    obtain ⟨less,_,out,built,_⟩ := FiveBoundary.inspect_data found
    have five := (FiveBoundary.compile_data built).1
    have no := selected_empty f (ports := ports) (by simpa [five] using large)
    simp [no,FourBoundary.privateNames,local_empty] at less

theorem aux_stuck {pins : Nat} (f : Formula) (large : 4 ≤ pins) :
    FourBoundary.Affine.Joint.Mixed.Aux.step ([],pad pins 8 f) = none := by
  cases h : FourBoundary.Affine.Joint.Mixed.Aux.step ([],pad pins 8 f)
  · rfl
  · obtain ⟨p,_,found⟩ := FourBoundary.Affine.Joint.Mixed.Aux.step_cases h
    rw [normalize_empty] at found
    obtain ⟨_,u,present,_⟩ := FourBoundary.Affine.Joint.Mixed.Aux.inspect_data found
    simp [selected_four_empty f p large,FourBoundary.privateNames] at present

theorem mixed_stuck {pins : Nat} (f : Formula) (large : 4 ≤ pins) :
    FourBoundary.Affine.Joint.Mixed.step ([],pad pins 8 f) = none := by
  cases h : FourBoundary.Affine.Joint.Mixed.step ([],pad pins 8 f)
  · rfl
  · obtain ⟨p,_,found⟩ := FourBoundary.Affine.Joint.Mixed.step_cases h
    rw [normalize_empty] at found
    obtain ⟨_,o,_,lt,_⟩ := FourBoundary.Affine.Joint.Mixed.inspect_data found
    simp [selected_four_empty f p large,FourBoundary.privateNames,local_empty] at lt

theorem joint_stuck {pins : Nat} (f : Formula) (large : 4 ≤ pins) :
    FourBoundary.Affine.Joint.step ([],pad pins 8 f) = none := by
  cases h : FourBoundary.Affine.Joint.step ([],pad pins 8 f)
  · rfl
  · obtain ⟨p,_,found⟩ := FourBoundary.Affine.Joint.step_cases h
    rw [normalize_empty] at found
    obtain ⟨_,used,_,_,_⟩ := FourBoundary.Affine.Joint.inspect_data found
    simp [selected_four_empty f p large,FourBoundary.privateNames,local_empty] at used

theorem five_stuck {pins : Nat} (f : Formula) (large : 5 ≤ pins) :
    FiveBoundary.step ([],pad pins 8 f) = none := by
  simp [FiveBoundary.step,wide_stuck f large,aux_stuck f (by omega : 4 ≤ pins)]

theorem subsumption_stuck {pins : Nat} (f : Formula) (large : 5 ≤ pins)
    (positive : OneSAT.positiveCheck f = true) :
    AffineSubsumption.step ([],pad pins 8 f) = none := by
  have stable : AffineSubsumption.pruneNormalized ([],pad pins 8 f) = ([],pad pins 8 f) := by
    rw [AffineSubsumption.pruneNormalized,normalize_empty,trim_positive _ (pad_positive positive)]
  simp [AffineSubsumption.step,stable,five_stuck f large]

theorem labels_lower (pins cap : Nat) (f : Formula) :
    offset pins cap ≤ (pad pins cap f).distinctVars.length :=
  (List.length_range (n := offset pins cap) ▸
    (List.nodup_range (n := offset pins cap)).length_le_of_subset
      (fun _ used => CNF.mem_distinctVars.mpr (ground_live pins cap f (List.mem_range.mp used))))

private theorem bounded_none {f : Formula} {k : Nat} (large : k < f.distinctVars.length) :
    FourBoundary.Affine.Joint.Mixed.boundedVerdict k ([],f) = none := by
  rw [FourBoundary.Affine.Joint.Mixed.boundedVerdict,normalize_empty]
  simp [FourBoundary.Affine.Joint.Mixed.boundedCore,show ¬ f.distinctVars.length ≤ k by omega]

private theorem verdict_none {f : Formula} (one : ∃ r ∈ f, r.length = 3) :
    FourBoundary.Affine.verdict ([],f) = none := by
  have no : FourBoundary.Affine.binaryInput f ≠ true := by
    intro yes
    obtain ⟨r,seen,width⟩ := one
    have cap := of_decide_eq_true (List.all_eq_true.mp yes r seen)
    omega
  have ok : XORSAT.solve [] = true := rfl
  simp [FourBoundary.Affine.verdict,no,ok]

/-- The board entry (including its joint fallback chain) declines the padded family. -/
theorem board_undecided {pins : Nat} (f : Formula) (large : 5 ≤ pins)
    (positive : OneSAT.positiveCheck f = true) (shape : f.IsExactThreeDistinct) :
    AffineSubsumption.solveBoard ([],pad pins 8 f) = none := by
  let b : Board := ([],pad pins 8 f)
  have enough4 : 4 ≤ pins := by omega
  have s₀ : FourBoundary.Affine.Joint.step b = none := joint_stuck f enough4
  have s₁ : FourBoundary.Affine.Joint.Mixed.step b = none := mixed_stuck f enough4
  have s₂ : FourBoundary.Affine.Joint.Mixed.Aux.step b = none := aux_stuck f enough4
  have s₃ : FiveBoundary.step b = none := five_stuck f large
  have s₄ : AffineSubsumption.step b = none := subsumption_stuck f large positive
  have redraw : AffineSubsumption.seed b = b := seed_positive _ (pad_shape shape) (pad_positive positive)
  have c₀ : FourBoundary.Affine.Joint.close b = b := by
    unfold FourBoundary.Affine.Joint.close
    cases b.2.length <;> simp [FourBoundary.Affine.Joint.run,s₀]
  have c₁ : FourBoundary.Affine.Joint.Mixed.close b = b := by
    unfold FourBoundary.Affine.Joint.Mixed.close
    cases b.2.length <;> simp [FourBoundary.Affine.Joint.Mixed.run,s₁]
  have c₂ : FourBoundary.Affine.Joint.Mixed.Aux.close b = b := by
    unfold FourBoundary.Affine.Joint.Mixed.Aux.close
    cases b.2.length <;> simp [FourBoundary.Affine.Joint.Mixed.Aux.run,s₂]
  have c₃ : FiveBoundary.close b = b := by
    unfold FiveBoundary.close
    cases b.2.length <;> simp [FiveBoundary.run,s₃]
  have c₄ : AffineSubsumption.close b = b := by
    unfold AffineSubsumption.close
    cases b.2.length <;> simp [AffineSubsumption.run,s₄]
  have verdict : FourBoundary.Affine.verdict b = none := verdict_none (pad_has_spoke pins 8 f)
  have tooMany : 7 < b.2.distinctVars.length := by
    have capacity := labels_lower pins 8 f
    have ground := ground_enough pins 8
    change 7 < (pad pins 8 f).distinctVars.length
    omega
  have d₁ : FourBoundary.Affine.Joint.Mixed.smallVerdict b = none := bounded_none (by omega : 4 < b.2.distinctVars.length)
  have d₂ : FourBoundary.Affine.Joint.Mixed.boundedVerdict 5 b = none := bounded_none (by omega : 5 < b.2.distinctVars.length)
  have d₃ : FourBoundary.Affine.Joint.Mixed.boundedVerdict 7 b = none := bounded_none tooMany
  change AffineSubsumption.solveBoard b = none
  simp [AffineSubsumption.solveBoard,redraw,c₄,FiveBoundary.solveBoard,c₃,FiveBoundary.finish,d₃,
    FourBoundary.Affine.Joint.Mixed.Aux.solveBoard,FourBoundary.Affine.Joint.Mixed.Aux.finish,c₂,d₂,
    FourBoundary.Affine.Joint.Mixed.solveBoard,FourBoundary.Affine.Joint.Mixed.finish,c₁,d₁,
    FourBoundary.Affine.Joint.solveBoard,c₀,verdict]

#print axioms seed_positive
#print axioms trim_positive
#print axioms wide_stuck
#print axioms five_stuck
#print axioms subsumption_stuck
#print axioms board_undecided

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut
