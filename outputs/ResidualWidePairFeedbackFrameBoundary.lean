import ResidualWidePairFeedbackModularBoundary
import ResidualAffineAbsorptionBarrier
import ResidualEmptyAffineBinaryFeedback

/-! After the modular recognizer returns an empty bank, the surviving
binary-frame routes still require a binary ordinary formula. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.Neighbourhood
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.EmptyAffine (extract_empty_of_linear)
open AffineBinaryAbsorption (binary)
open DistinctSupports (DistinctThree)

namespace LinearBoundary

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private theorem distinctThree {f : CNF Nat} (linear : HornPair.LinearThree f) : DistinctThree f := by
  refine ⟨linear.1,?_⟩
  intro r hr q hq supports
  by_contra different
  have bound := linear.2 r hr q hq different
  rw [supports,Finset.inter_self,(linear.1 q hq).2] at bound
  omega

private theorem prepare_eq {f : CNF Nat} (linear : HornPair.LinearThree f) :
    AffineAbsorption.prepare (f,[]) = (([],f),[]) := by
  have noUnits : f.filter MixedAffine.isUnit = [] :=
    List.filter_eq_nil_iff.mpr fun r hr => by simp [MixedAffine.isUnit,(linear.1 r hr).1]
  have empty : MixedAffine.equations f = [] := by
    simp [MixedAffine.equations,extract_empty_of_linear linear,noUnits]
  have retained : AffineAbsorption.retain ([],f) = f := by
    have same := congrArg Prod.snd (AffineAbsorption.reduce_fixed_distinct_support (distinctThree linear))
    change AffineAbsorption.retain (MixedAffine.equations f,f) = f at same
    rwa [empty] at same
  simp [AffineAbsorption.prepare,empty,retained]

private theorem noBinaryRows {f : CNF Nat} (linear : HornPair.LinearThree f) :
    f.filter binary = [] := List.filter_eq_nil_iff.mpr fun r hr =>
  by simp [binary,(linear.1 r hr).1]

private theorem notBinary {f : CNF Nat} (linear : HornPair.LinearThree f) (live : f ≠ []) :
    f.all binary = false := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f live
  apply Bool.eq_false_iff.mpr
  intro all
  have ok := List.all_eq_true.mp all r hr
  simp [binary,(linear.1 r hr).1] at ok

private theorem rankOne_prepare_rows {f : CNF Nat} (linear : HornPair.LinearThree f) :
    (AffineFrameRankOne.prepare f).2 = f := by
  have fixed := AffineAbsorption.reduce_fixed_distinct_support (distinctThree linear)
  let state : AffineAbsorption.State := AffineFrameFeedback.enrich ([],f)
  have frame : AffineBinaryAbsorption.frame state = (state.1,[]) := by
    simp [state,AffineFrameFeedback.enrich,AffineBinaryAbsorption.frame,noBinaryRows linear]
  have every (a : Nat → Bool) : state.1.Holds a := by
    change AffineSystem.Holds ([] ++ AffineFrameConsequences.hull (f.filter binary)) a
    rw [List.nil_append,noBinaryRows linear]
    exact AffineFrameConsequences.hull_holds (f := []) (by simp) (by simp)
  have retained : AffineAbsorption.retain ([],f) = f := by
    have prep := prepare_eq linear
    have empty := congrArg (fun a => a.1.1) prep
    change MixedAffine.equations f = [] at empty
    have rows := congrArg (fun a => a.1.2) prep
    change AffineAbsorption.retain (MixedAffine.equations f,f) = f at rows
    rwa [empty] at rows
  rw [AffineFrameRankOne.prepare,fixed]
  change (AffineBinaryAbsorption.prune state).2 = f
  unfold AffineBinaryAbsorption.prune
  rw [frame]
  apply List.filter_eq_self.mpr
  intro r hr
  have kept : r ∈ AffineAbsorption.retain ([],f) := retained.symm ▸ hr
  have notImplied : ConsequenceClosure.affineImplies [] r ≠ true := by
    have test := (List.mem_filter.mp kept).2
    simpa [AffineAbsorption.retain] using test
  have notProved : AffineBinaryAbsorption.proves (state.1,[]) r ≠ true := by
    intro yes
    apply notImplied
    apply (AffineAbsorption.affineImplies_exact ..).mpr
    intro a _
    exact AffineBinaryAbsorption.proves_sound yes (every a) rfl
  simp [AffineBinaryAbsorption.keep,notProved]

theorem periods_declines {f : CNF Nat} (linear : HornPair.LinearThree f) (live : f ≠ []) (k cap : Nat) :
    Periods.decideCNF k cap f = none := by
  have no := notBinary linear live
  have direct : LeafMessages.extract f = ([],f) := congrArg Prod.fst (prepare_eq linear)
  have grounded : Grounded.prepareCNF f = ([],f) := by
    unfold Grounded.prepareCNF
    rw [direct]
    rfl
  have fixed := AffineAbsorption.reduce_fixed_distinct_support (distinctThree linear)
  have rankOne : AffineFrameRankOne.decideCNF f = none := by
    simp [AffineFrameRankOne.decideCNF,rankOne_prepare_rows linear,AffineFrameRankOne.solveState,
      AffineBinaryAbsorption.solveBinary,AffineFrameRankOne.rankSolve,no]
  have partition : Partition.solve k ([],f) = none := by
    simp [Partition.solve,Partition.run,SharedFrame.solveRank,no]
  simp [Periods.decideCNF,Periods.attempt,grounded,Grounded.decideCNF,Grounded.attempt,Grounded.compile,
    Scaffold.decideCNF,Scaffold.solve,Scaffold.attempt,Scaffold.compile,direct,Partition.decideCNF,
    fixed,partition,BinaryFrameMonomials.decideCNF,rankOne,BinaryFrameMonomials.solveCap,no]

end LinearBoundary
end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold


namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.FrameBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.LinearBoundary
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

theorem recognized_declines {f : CNF Nat} (yes : recognizes f = true) (k cap : Nat) :
    IndexedProbing.Closure.decideCNF k cap f = none := by
  obtain ⟨shape,form⟩ := (recognizes_exact f).mp yes
  rw [form, pad_portfolio_eq_prior shape]
  rw [ModularBoundary.recognized_eq_periods (recognizes_pad shape) k cap]
  apply periods_declines (pad_shape shape).1 _ k cap
  intro empty
  have size := pad_length (decode f)
  simp [empty] at size

theorem reduction_declines (g : Padding.Gadget) (f : CNF Nat) (k cap : Nat) :
    IndexedProbing.Closure.decideCNF k cap (reduce g f) = none :=
  recognized_declines (reduce_recognized g f) k cap

theorem portfolio_cannot_cover_sat (g : Padding.Gadget) (k cap : Nat) :
    ¬ (∀ f ∈ ThreeSAT, IndexedProbing.Closure.decideCNF k cap (reduce g f) = some true) := by
  intro covers
  have sat : ([] : CNF Nat) ∈ ThreeSAT := ⟨by simp,fun _ => false,by simp⟩
  have hit := covers [] sat
  rw [reduction_declines] at hit
  contradiction

private abbrev C := encCNF

/-- On the recognized family return the same abstention directly. -/
def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  if recognizes f then none else MatchingFrame.decideCNF k cap f

theorem decideCNF_agrees (k cap : Nat) (f : CNF Nat) :
    decideCNF k cap f = IndexedProbing.Closure.decideCNF k cap f := by
  unfold decideCNF
  split
  · rename_i yes
    exact (recognized_declines yes k cap).symm
  · exact MatchingFrame.decideCNF_agrees k cap f

theorem decideCNF_poly (k cap : Nat) :
    ComputableInPolyTime (decideCNF k cap) C (encOption encBool) :=
  recognizes_poly.ite (const none) (MatchingFrame.decideCNF_poly k cap)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.FrameBoundary

