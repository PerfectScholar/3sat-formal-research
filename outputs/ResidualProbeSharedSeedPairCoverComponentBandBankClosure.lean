import ResidualProbeSharedSeedPairCoverComponentBandBankGap
import ResidualProbeSharedSeedPairFixedPointCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Leaves.Closure.Joint.Neighborhood (ValidRule)
open Leaves.Closure.Joint
open DoubleCover (lifted)
open Pivot (Exact)
open Function

def close (g : Edges) : PeelPacket := Neighborhood.run discover g

private theorem discover_valid : ValidRule discover := by
  intro g p found
  exact discovered_rule found

theorem close_stops (g : Edges) : discover (close g).1 = none :=
  Neighborhood.run_stops discover_valid g

theorem close_idempotent (g : Edges) : close (close g).1 = ((close g).1,0) :=
  Neighborhood.run_idempotent discover_valid g

theorem close_exact {g : Edges} {n : Nat} (best : Exact (close g).1 n) :
    Exact g ((close g).2+n) := Neighborhood.run_exact discover_valid best

theorem close_budget (q : FixedPadding.Query) :
    DoubleCover.Tie.FixedPoint.within q ↔
      (close q.1).2 ≤ q.2 ∧ DoubleCover.Tie.FixedPoint.within ((close q.1).1,q.2-(close q.1).2) := by
  obtain ⟨n,best⟩ := Pendant.exact_exists (close q.1).1
  change DoubleCover.Tie.FixedPoint.within (q.1,q.2) ↔ _
  rw [Pendant.within_cost (close_exact best),Pendant.within_cost best]
  omega

theorem discovered_double_lifts {g : Edges} {p : PeelPacket} {n : Nat} (found : discover g = some p)
    (best : Exact (lifted p.1) n) : Exact (lifted g) (2*p.2+n) := by
  obtain ⟨_,a,_,_,first,_⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨_,b,_,_,pair,_⟩ := List.findSome?_eq_some_iff.mp first
  exact (crown_double_cost (g := g) (side := candidate g a b) pair best).1

theorem close_double_exact {g : Edges} {n : Nat} (tail : Exact (lifted (close g).1) n) :
    Exact (lifted g) (2*(close g).2+n) := by
  let step := Neighborhood.step discover
  have lift (rounds : Nat) (s : (Edges × Nat) × Bool)
      (best : Exact (lifted (((step^[rounds]) s).1.1)) n) :
      ∃ paid, ((step^[rounds]) s).1.2 = s.1.2+paid ∧ Exact (lifted s.1.1) (2*paid+n) := by
    induction rounds generalizing s with
    | zero => exact ⟨0,by simp,by simpa using best⟩
    | succ r ih =>
      rw [iterate_succ_apply] at best ⊢
      obtain ⟨paid,cost,old⟩ := ih (step s) best
      cases stopped : s.2
      · cases h : discover s.1.1 with
        | none => exact ⟨paid,by simpa [step,Neighborhood.step,stopped,h] using cost,
            by simpa [step,Neighborhood.step,stopped,h] using old⟩
        | some p =>
          have residual : Exact (lifted p.1) (2*paid+n) := by
            simpa [step,Neighborhood.step,stopped,h] using old
          have full := discovered_double_lifts h residual
          have total : 2*p.2+(2*paid+n) = 2*(p.2+paid)+n := by omega
          refine ⟨p.2+paid,?_,total ▸ full⟩
          simpa [step,Neighborhood.step,stopped,h,Nat.add_assoc] using cost
      · exact ⟨paid,by simpa [step,Neighborhood.step,stopped] using cost,
          by simpa [step,Neighborhood.step,stopped] using old⟩
  obtain ⟨paid,cost,old⟩ := lift ((vertices g).length+1) ((g,0),false) tail
  have charge : (close g).2 = paid := by simpa [close,Neighborhood.run,step] using cost
  exact charge.symm ▸ old

theorem close_preserves_scaled_gap {g : Edges} {i b : Nat}
    (integer : Exact (close g).1 i) (relaxed : Exact (lifted (close g).1) b) :
    Exact g ((close g).2+i) ∧ Exact (lifted g) (2*(close g).2+b) ∧
      2*((close g).2+i)-(2*(close g).2+b) = 2*i-b :=
  ⟨close_exact integer,close_double_exact relaxed,by omega⟩

theorem close_poly : ComputableInPolyTime close (encList (encPair encNat encNat))
    (encPair (encList (encPair encNat encNat)) encUnary) :=
  Neighborhood.run_poly discover_poly discover_valid

theorem no_pin_at_global_fixed_point {g : Edges} (stopped : DoubleCover.Tie.simplify g = none) :
    DoubleCover.Tie.pick g = none := by
  have empty : DoubleCover.simplify g = none := by
    cases earlier : DoubleCover.simplify g <;> simp [DoubleCover.Tie.simplify,earlier] at stopped ⊢
  cases h : DoubleCover.Tie.pick g <;> simp [DoubleCover.Tie.simplify,empty,DoubleCover.Tie.extra,h] at stopped ⊢

theorem no_pair_at_global_fixed_point {g : Edges} (stopped : DoubleCover.Tie.simplify g = none) :
    discover g = none := no_pair_after_global_stall (no_pin_at_global_fixed_point stopped)

theorem close_eq_of_no_pair {g : Edges} (stopped : discover g = none) : close g = (g,0) := by
  have first : Neighborhood.step discover ((g,0),false) = ((g,0),true) :=
    by simp [Neighborhood.step,stopped]
  have frozen : Neighborhood.step discover ((g,0),true) = ((g,0),true) := rfl
  unfold close Neighborhood.run
  rw [iterate_succ_apply,first,iterate_fixed frozen]

def ClosedCover : Set FixedPadding.Query := {q | discover q.1 = none ∧ DoubleCover.Tie.FixedPoint.within q}

theorem vertex_cover_to_closed : PolyTimeReducible encVertexCoverInstance
    DoubleCover.Tie.FixedPoint.encQuery VertexCover ClosedCover := by
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨reduce,DoubleCover.Tie.FixedPoint.reduce_poly,fun q => ?_⟩
  change q ∈ VertexCover ↔ discover (reduce q).1 = none ∧ DoubleCover.Tie.FixedPoint.within (reduce q)
  exact (DoubleCover.Tie.FixedPoint.reduce_correct q).symm.trans
    ⟨fun ok => ⟨no_pair_at_global_fixed_point (DoubleCover.Tie.FixedPoint.reduce_fixed q),ok⟩,And.right⟩

theorem closed_cover_npHard : NPHard DoubleCover.Tie.FixedPoint.encQuery ClosedCover :=
  VertexCover_npComplete.2.trans vertex_cover_to_closed

theorem P_eq_NP_of_closed_solver (solve : FixedPadding.Query → Bool)
    (time : ComputableInPolyTime solve DoubleCover.Tie.FixedPoint.encQuery encBool)
    (answers : ∀ q, discover q.1 = none → (solve q = true ↔ DoubleCover.Tie.FixedPoint.within q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply VertexCover_npComplete.P_eq_NP_of_mem_P _ enc
  let reduce := DoubleCover.Tie.FixedPoint.reduce
  refine ⟨solve ∘ reduce,time.comp DoubleCover.Tie.FixedPoint.reduce_poly,?_⟩
  intro q
  exact ((answers _ (no_pair_at_global_fixed_point (DoubleCover.Tie.FixedPoint.reduce_fixed q))).trans
    (DoubleCover.Tie.FixedPoint.reduce_correct q)).symm

theorem one_edge_separates : discover [(0,1)] = none ∧ (DoubleCover.Tie.pick [(0,1)]).isSome := by
  decide +kernel

open DoubleCover.Tie.FixedPoint (pad)
open DoubleCover.Tie.FixedPoint.Coverage (cycleSix twoTriangles fixed_opposite_answers same_counts)

theorem opposed_fixed_answers :
    (let g := pad cycleSix; close g = (g,0) ∧ DoubleCover.Tie.FixedPoint.within (g,27)) ∧
    (let g := pad twoTriangles; close g = (g,0) ∧ ¬DoubleCover.Tie.FixedPoint.within (g,27)) := by
  obtain ⟨⟨yesStop,yes⟩,⟨noStop,no⟩⟩ := fixed_opposite_answers
  exact ⟨⟨close_eq_of_no_pair (no_pair_at_global_fixed_point yesStop),yes⟩,
    ⟨close_eq_of_no_pair (no_pair_at_global_fixed_point noStop),no⟩⟩

theorem opposed_same_double_optimum :
    (let g := pad cycleSix; Exact (lifted g) 42 ∧ close g = (g,0) ∧ DoubleCover.Tie.FixedPoint.within (g,27)) ∧
    (let g := pad twoTriangles; Exact (lifted g) 42 ∧ close g = (g,0) ∧ ¬DoubleCover.Tie.FixedPoint.within (g,27)) := by
  obtain ⟨⟨yesStop,_⟩,⟨noStop,_⟩⟩ := fixed_opposite_answers
  obtain ⟨yesCount,_,noCount,_⟩ := same_counts
  have yesCost := DoubleCover.Tie.stalled_lifted_exact (no_pin_at_global_fixed_point yesStop)
  have noCost := DoubleCover.Tie.stalled_lifted_exact (no_pin_at_global_fixed_point noStop)
  exact ⟨⟨yesCount ▸ yesCost,opposed_fixed_answers.1⟩,⟨noCount ▸ noCost,opposed_fixed_answers.2⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition
