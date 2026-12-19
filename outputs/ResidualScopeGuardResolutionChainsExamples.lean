import ResidualScopeGuardResolutionChains
import ResidualScopeGuardMatchingTwoChainsExamples
import ResidualPhaseRelativeBorderClauseRefutationUniformHardness

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardResolutionChains.Examples

open Cslib.Logic.PL
open ProjectionWidth.NarrowAffine (narrow narrow_mem pairRows_mem)

def delayed : CNF Nat :=
  [[(0,true),(1,true),(2,false)],[(1,false),(2,true),(3,false)],
   [(1,false),(2,false),(3,true)],[(0,false),(1,false),(2,true)],
   [(0,true),(1,true),(3,false)],[(0,false),(2,false),(3,false)],
   [(0,true),(2,true),(3,true)]]

theorem delayed_order : (narrow delayed).filter GuardFactor.short = [] ∧
    (atRound (prepare delayed) 2).contains [(1,false),(2,true)] = true := by
  refine ⟨by decide +kernel,List.contains_iff_mem.mpr ?_⟩
  let intermediate : Clause Nat := [(1,false),(2,true),(3,true)]
  have learned : intermediate ∈ atRound (prepare delayed) 1 := by
    change intermediate ∈ step (prepare delayed) []
    exact step_adds (by decide +kernel) (by decide +kernel)
  change [(1,false),(2,true)] ∈ step (prepare delayed) (atRound (prepare delayed) 1)
  apply step_adds (by decide +kernel)
  apply narrow_mem.mpr
  refine ⟨[(1,false),(2,true),(3,false)],List.mem_append_left _ (by decide +kernel),
    intermediate,List.mem_append_right _ learned,?_⟩
  exact pairRows_mem.mpr ⟨by decide,(3,false),by decide,by decide,rfl⟩

theorem delayed_first_round_declines :
    GuardMatchingTwoChains.solve (delayed ++ (narrow delayed).filter GuardFactor.short) = none := by
  rw [delayed_order.1,List.append_nil]
  exact GuardMatchingTwoChains.unframed_exact_three_declines (by decide +kernel) (by decide +kernel)

private def firstModel (v : Nat) : Bool := v == 0 || v == 2
private def secondModel (v : Nat) : Bool := v == 0 || v == 3
private def thirdModel (v : Nat) : Bool := v == 1 || v == 2 || v == 3

def extraModel (v : Nat) : Bool := BoundaryStates.majority (firstModel v) (secondModel v) (thirdModel v)

theorem binary_consequence_gap (g : CNF Nat) (binary : ∀ r ∈ g, r.length ≤ 2)
    (consequence : ∀ a, delayed.eval a = true → g.eval a = true) :
    g.eval extraModel = true ∧ delayed.eval extraModel = false := by
  refine ⟨?_,by decide +kernel⟩
  exact BinaryCoreSummary.widthTwo_majority g binary firstModel secondModel thirdModel
    (consequence _ (by decide +kernel)) (consequence _ (by decide +kernel)) (consequence _ (by decide +kernel))

def delayedSides : GuardMatchingTwoChains.Sides := ([(2,false),(0,true),(1,false)],[(3,true)])

private theorem first_round_row {r : Clause Nat} (allowed : r ∈ (prepare delayed).2)
    (derived : r ∈ narrow delayed) : r ∈ atRound (prepare delayed) 1 :=
  step_adds allowed (by simpa [prepare] using derived)

private theorem second_round_row {r p q : Clause Nat} (allowed : r ∈ (prepare delayed).2)
    (hp : p ∈ delayed ++ atRound (prepare delayed) 1) (hq : q ∈ delayed ++ atRound (prepare delayed) 1)
    (pair : r ∈ ProjectionWidth.NarrowAffine.pairRows p q) : r ∈ atRound (prepare delayed) 2 :=
  step_adds allowed (narrow_mem.mpr ⟨p,hp,q,hq,pair⟩)

private theorem frame_has {r : Clause Nat} (short : GuardFactor.short r = true)
    (h : r ∈ atRound (prepare delayed) 2) : r ∈ GuardFactor.frame (strengthen delayed) := by
  have enough : 2 ≤ (prepare delayed).2.length := by
    rw [candidate_count,show delayed.distinctVars.length = 4 by decide +kernel]
    decide
  have fromClosure := close_contains_round (prepare delayed) enough h
  exact List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_filter.mpr ⟨fromClosure,short⟩),short⟩

theorem delayed_links : (GuardAnchorChain.links delayedSides.1) ⊆ GuardFactor.frame (strengthen delayed) := by
  intro r hr
  change r ∈ [[(2,true),(0,true)],[(0,false),(1,false)]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · apply frame_has (by decide)
    exact second_round_row (p := [(0,true),(2,true),(3,true)]) (q := [(2,true),(0,true),(3,false)])
      (by decide +kernel) (List.mem_append_left _ (by decide +kernel))
      (List.mem_append_right _ (first_round_row (by decide +kernel) (by decide +kernel))) (by decide +kernel)
  · apply frame_has (by decide)
    exact second_round_row (p := [(0,false),(1,false),(2,true)]) (q := [(0,false),(1,false),(2,false)])
      (by decide +kernel) (List.mem_append_left _ (by decide +kernel))
      (List.mem_append_right _ (first_round_row (by decide +kernel) (by decide +kernel))) (by decide +kernel)

theorem delayed_decision_with_chains : GuardMatchingTwoChains.finish (strengthen delayed,delayedSides) = some true := by
  let p : GuardMatchingTwoChains.Trial := (strengthen delayed,delayedSides)
  have ready : GuardMatchingTwoChains.check p = true := by
    apply (GuardMatchingTwoChains.check_exact p).mpr
    intro a base
    exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp base r (delayed_links used)),rfl⟩
  have scope : ∀ v ∈ delayed.distinctVars, v ∈ delayedSides.1.map Prod.fst ∨ v ∈ delayedSides.2.map Prod.fst := by
    decide +kernel
  have covered : ∀ v ∈ p.1.distinctVars, v ∈ p.2.1.map Prod.fst ∨ v ∈ p.2.2.map Prod.fst :=
    fun v hv => scope v (strengthen_names delayed hv)
  have model : p.1.Satisfiable := ⟨firstModel,(strengthen_eval delayed firstModel).trans (by decide +kernel)⟩
  have solved := (GuardMatchingTwoChains.scan_exact ready covered).mpr model
  change GuardMatchingTwoChains.finish p = _
  simp [GuardMatchingTwoChains.finish,ready,solved]

theorem fano_stalls : close (prepare NAE.fano) = [] ∧
    solve NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  have empty : close (prepare NAE.fano) = [] := close_inert (by decide +kernel)
  refine ⟨empty,?_,?_⟩
  · unfold solve strengthen
    rw [empty,List.filter_nil,List.append_nil]
    exact GuardMatchingTwoChains.unframed_exact_three_declines (by decide +kernel) (by decide +kernel)
  · exact ProjectionWidth.RelativeBorder.ClauseRefutation.fano_unsatisfiable

end CanonicalResidual.PinSummary.ExteriorScope.GuardResolutionChains.Examples
