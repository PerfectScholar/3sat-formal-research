import ResidualWidePairFeedbackBoundaryHardness
import ResidualImplicationSyndromeScaffoldPeriodsNative

/-! The modular stages share a raw exact-one packet recognizer. Pure ternary
inputs with distinct names in every row bypass all these stages together. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

namespace PureTernary

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

theorem recover_eq_nil {f : CNF Nat} (width : ∀ r ∈ f, r.length = 3) : recover f = [] := by
  have confirmFalse (r : Clause Nat) : confirmed f r = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have edges := (Bool.and_eq_true_iff.mp yes).2
    have inside : Barrier.edge (Barrier.triple r).1 (Barrier.triple r).2.1 ∈ f :=
      List.contains_iff_mem.mp (List.all_eq_true.mp edges _ (by simp [Barrier.edges]))
    have impossible := width _ inside
    simp [Barrier.edge] at impossible
  simp [recover,confirmFalse]

private theorem contract_empty {f : CNF Nat} (distinct : ∀ r ∈ f,(r.map Prod.fst).Nodup) :
    SignedQuotient.contract (SignedQuotient.buildPlan ([],[])) f = f := by
  have plan : SignedQuotient.buildPlan ([],[]) = [] := rfl
  have rename : SignedPropagationSubstitution.rename (CommonQuotient.lookup []) =
      (id : Literal Nat → Literal Nat) := by
    funext l
    cases l
    rfl
  have keep : (f.filter fun r => !SignedPropagationSubstitution.tautology r) = f := by
    apply List.filter_eq_self.mpr
    intro r hr
    have injective := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst (distinct r hr))).mp
      (distinct r hr)
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro conflict
    obtain ⟨⟨v,b⟩,first,second⟩ := List.any_eq_true.mp conflict
    have opposite : (v,!b) ∈ r := List.contains_iff_mem.mp second
    have hit := injective (v,b) first (v,!b) opposite rfl
    cases b <;> simp at hit
  rw [plan,SignedQuotient.contract,SignedPropagationSubstitution.rewrite,rename]
  simp only [List.map_id,List.map_id',keep,HornPair.clean]
  simpa using (List.map_congr_left
    (fun r hr => List.dedup_eq_self.mpr (List.Nodup.of_map Prod.fst (distinct r hr))) :
    f.map List.dedup = f.map id)

private theorem prepared_empty :
    ModNineDense.Projection.project (Nine.compile9 []) = some ⟨0,[]⟩ := by
  decide +kernel

private theorem empty_close :
    Nine.Projection.Closure.close ([],⟨0,[]⟩) = some (false,[]) := by
  decide +kernel

theorem discover_eq_empty {f : CNF Nat} (width : ∀ r ∈ f,r.length = 3) :
    Nine.Projection.Closure.PairHull.discover f = some [] := by
  rw [Nine.Projection.Closure.PairHull.discover,Nine.Projection.Closure.prepare,
    recover_eq_nil width,prepared_empty]
  exact (show Nine.Projection.Closure.PairHull.afterClosure ([],⟨0,[]⟩) = some [] by decide +kernel)

theorem signedTriples_eq_periods {f : CNF Nat} (live : f ≠ []) (width : ∀ r ∈ f,r.length = 3)
    (distinct : ∀ r ∈ f,(r.map Prod.fst).Nodup) (k cap : Nat) :
    Nine.Projection.Closure.PairHull.SignedTriples.decideCNF k cap f = Periods.decideCNF k cap f := by
  have empty := recover_eq_nil width
  have signedNone : Nine.Projection.Closure.PairHull.SignedTriples.tryTriples k cap f = none := by
    rw [Nine.Projection.Closure.PairHull.SignedTriples.tryTriples,discover_eq_empty width]
    rfl
  have pairIdentity : Nine.Projection.Closure.PairHull.contract [] f = f := by
    change SignedQuotient.contract (SignedQuotient.buildPlan ([],[])) (f ++ []) = f
    rw [List.append_nil,contract_empty distinct]
  have noClose : Nine.Projection.Closure.learn f = some [] := by
    rw [Nine.Projection.Closure.learn,Nine.Projection.Closure.prepare,empty,prepared_empty]
    exact (show (Nine.Projection.Closure.close ([],⟨0,[]⟩)).map Prod.snd = some [] by
      rw [empty_close]
      rfl)
  have noProject : Nine.Projection.learn f = some [] := by
    rw [Nine.Projection.learn,Nine.Projection.bank,empty,prepared_empty]
    decide +kernel
  have noFold : TriangleCell.Refold.rawFold f = none := by
    rw [TriangleCell.Refold.rawFold,empty]
    have notCovered : TriangleCell.Refold.coversRaw f [] = false := by
      cases f with
      | nil => exact (live rfl).elim
      | cons r tail => simp [TriangleCell.Refold.coversRaw,Barrier.render,Barrier.parityPart,Barrier.binaryPart]
    simp only [notCovered,Bool.false_eq_true,ite_false]
  have noReject : Nine.reject f = false := by
    rw [Nine.reject,empty]
    decide +kernel
  have noBank : Differences.ZeroSums.bankFor f = some [] := by
    rw [Differences.ZeroSums.bankFor,empty]
    decide +kernel
  have zeroIdentity : Differences.ZeroSums.contract [] f = f :=
    contract_empty distinct
  rw [Nine.Projection.Closure.PairHull.SignedTriples.decideCNF,signedNone,Option.orElse_none,
    Nine.Projection.Closure.PairHull.decideCNF,Nine.Projection.Closure.PairHull.tryHull,
    discover_eq_empty width,Option.elim_some,pairIdentity]
  cases answer : Periods.decideCNF k cap f <;>
    simp [Nine.Projection.Closure.decideCNF,noClose,Nine.Projection.Closure.finish,Nine.Projection.decideCNF,
      noProject,Nine.Projection.finish,Differences.clash,Nine.decideCNF,noFold,Nine.fallback,noReject,
      Differences.ZeroSums.decideCNF,noBank,Differences.ZeroSums.finish,zeroIdentity,Differences.finish,
      Differences.units,answer]

end PureTernary
end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting


namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.ModularBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Padding (Gadget Shape)

open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.PureTernary (signedTriples_eq_periods)

private abbrev C := encCNF

theorem recognized_eq_periods {f : CNF Nat} (yes : recognizes f = true) (k cap : Nat) :
    TwoWideBinaryClosure.Prior.decideCNF k cap f = Periods.decideCNF k cap f := by
  obtain ⟨shape,form⟩ := (recognizes_exact f).mp yes
  rw [form]
  have pure := (MatchingFrame.linearlyPlaced_of_linear (pad_shape shape).1).pure
  have nonempty : pad (decode f) ≠ [] := by
    intro empty
    have length := pad_length (decode f)
    simp [empty] at length
  exact signedTriples_eq_periods nonempty
    (fun r hr => ((pad_shape shape).1.1 r hr).1) pure.separated k cap

/-- Skip every modular pass for a recognized four-block input. -/
def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  if recognizes f then Periods.decideCNF k cap f else MatchingFrame.decideCNF k cap f

theorem decideCNF_agrees (k cap : Nat) (f : CNF Nat) :
    decideCNF k cap f = FeedbackPadding.decideCNF k cap f := by
  unfold decideCNF FeedbackPadding.decideCNF
  split
  · rename_i recognized
    exact (recognized_eq_periods recognized k cap).symm
  · rfl

theorem decideCNF_poly (k cap : Nat) :
    ComputableInPolyTime (decideCNF k cap) C (encOption encBool) :=
  recognizes_poly.ite (Periods.decideCNF_poly k cap) (MatchingFrame.decideCNF_poly k cap)

theorem reduce_hits_periods (g : Gadget) (f : CNF Nat) (k cap : Nat) :
    IndexedProbing.Closure.decideCNF k cap (reduce g f) = Periods.decideCNF k cap (reduce g f) := by
  rw [← FeedbackPadding.decideCNF_agrees,reduce_hits_prior]
  exact recognized_eq_periods (reduce_recognized g f) k cap

theorem P_eq_NP_if_periods_covers_sat (g : Gadget) (k cap : Nat)
    (covers : ∀ f ∈ ThreeSAT, Periods.decideCNF k cap (reduce g f) = some true)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_if_prior_covers_sat g k cap _ enc
  intro f yes
  rw [recognized_eq_periods (reduce_recognized g f) k cap]
  exact covers f yes

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.ModularBoundary

