import ResidualWidePairFeedbackFixed
import ResidualTwoWideBinaryClosureBarrier

/-! Identify the first older backend that still receives the original
formula after the matching and binary-learning layers all abstain. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base falsifiable falsifiable_exact)
open TwoClauseConsequences (wideRows denial denial_exact)
open PooledUnits.TriangleFree.Padding (Shape)
open MatchingFrame (linearlyPlaced_of_linear)

set_option maxHeartbeats 1700000

theorem pure_certify_none {g : CNF Nat} (pure : Bare.Pure g) (live : g ≠ []) :
    TwoWideBinaryClosure.certify (TwoWideBinaryClosure.prepare g) [] = none := by
  have empty : base g = [] := Bare.base_empty pure
  have wide : wideRows g = g := Bare.wide_eq_self pure
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil g live
  have names : (q.map Prod.fst).Nodup := pure.separated q hq
  have unique := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst names)).mp names
  have consistent : MatchingFrame.Consistent (denial q) := by
    intro a ha b hb same
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    have eq : x = y := unique x hx y hy same
    rw [eq]
  obtain ⟨a,baseGood,unitsHold⟩ := MatchingFrame.extends_of_row_choices (t := [])
    (by simp) consistent (by simp)
  have canBeFalse : falsifiable (GuardImplicationTable.build ([] : CNF Nat)) q = true :=
    (falsifiable_exact (by simp) q).mpr ⟨a,baseGood,(denial_exact a q).mp unitsHold⟩
  have openFrame : (GuardImplicationTable.build ([] : CNF Nat)).1 = false := by decide +kernel
  have oneFails : (g.all fun r => !falsifiable (GuardImplicationTable.build ([] : CNF Nat)) r) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    have cannot := List.all_eq_true.mp all q hq
    simp [canBeFalse] at cannot
  simp [TwoWideBinaryClosure.certify,TwoWideBinaryClosure.frame,TwoWideBinaryClosure.prepare,
    empty,wide,openFrame,oneFails]

theorem pad_cached_eq_prior {f : CNF Nat} (shape : Shape f) (k cap : Nat) :
    TwoWideBinaryClosure.Cached.decideCNF k cap (pad f) =
      TwoWideBinaryClosure.Prior.decideCNF k cap (pad f) := by
  have pure := (linearlyPlaced_of_linear (pad_shape shape).1).pure
  have live : pad f ≠ [] := by
    intro empty
    have length := pad_length f
    simp [empty] at length
  rw [TwoWideBinaryClosure.Cached.decideCNF_eq]
  unfold TwoWideBinaryClosure.decideCNF TwoWideBinaryClosure.tryClosed TwoWideBinaryClosure.finish
  dsimp only
  rw [TwoWideBinaryClosure.linear_close_empty (pad_shape shape).1,pure_certify_none pure live]
  simp only [Option.orElse_none,List.append_nil]
  cases TwoWideBinaryClosure.Prior.decideCNF k cap (pad f) <;> rfl

theorem pad_portfolio_eq_prior {f : CNF Nat} (shape : Shape f) (k cap : Nat) :
    IndexedProbing.Closure.decideCNF k cap (pad f) =
      TwoWideBinaryClosure.Prior.decideCNF k cap (pad f) :=
  (pad_portfolio_eq_cached shape k cap).trans (pad_cached_eq_prior shape k cap)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

