import ResidualPairRowSummaryClosure
import ResidualPairEraseSemanticHardnessControls

namespace CanonicalResidual.PairRowSummary.Controls

open Cslib.Logic.PL

set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

private def switched (sign : Bool) : CNF Nat :=
  [[(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,true)],
   [(0,false),(1,false),(3,true)],[(0,false),(1,true),(3,sign)]]

private def anchor : CNF Nat :=
  [[(4,false),(2,true),(3,true)],[(4,true),(2,true),(3,true)],
   [(5,false),(2,true),(3,true)],[(5,true),(2,true),(3,true)]]

private def target : Clause Nat := [(2,true),(3,true)]
private def twoRegions (sign : Bool) : CNF Nat := switched sign ++ anchor

theorem routes_need_different_phases :
    target ∉ seeds (switched true,(0,1)) ∧
    certifies 0 (switched true,(0,1)) target = true ∧
    (JointPivot.pool (switched true,(0,1))).all (fun g =>
      !(g.all (CoveredPivot.coveredPair [target]))) = true := by
  decide +kernel

theorem sign_controls :
    certifies 0 (twoRegions true,(0,1)) target = true ∧
    certifies 0 (twoRegions false,(0,1)) target = false ∧
    certifies 0 (twoRegions true,(4,5)) target = true ∧
    certifies 0 (twoRegions false,(4,5)) target = true := by
  decide +kernel

theorem switched_exact (a : Nat → Bool) :
    (PairProjection.localProjection (switched true,(0,1))).eval a = true ↔
      a 2 = true ∨ a 3 = true := by
  have hit := (routes_need_different_phases.2.1)
  rw [matches_exact hit a]
  simp [target,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem two_regions_full_reduction :
    proposal 0 (twoRegions true) target = [target] ∧
    (step 0 (twoRegions true)).length = 1 ∧ (close 0 (twoRegions true)).length = 1 := by
  decide +kernel

theorem distinct_support_retained :
    (∀ r ∈ twoRegions true, r.IsExactThreeDistinct) ∧ target.length = 2 := by
  exact ⟨(Cslib.Complexity.EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),rfl⟩

private def twin : CNF Nat :=
  [[(30,false),(31,false),(2,true)],[(30,false),(31,true),(2,true)],
   [(30,true),(31,false),(2,true)],[(30,true),(31,true),(2,true)]]

private def priorRejected : CNF Nat := PairEraseSemantic.raw PairEraseSemantic.liveCube ++ twin
private def previousPairs : PairPrefixRefute.Picks := [(0,1),(30,31)]
private def zRow : Clause Nat := [(2,true)]

theorem previous_rejected_still_rejects : PairPrefixRefute.batchReady 2 priorRejected previousPairs = false := by
  decide +kernel

theorem previous_matches :
    ∀ p ∈ previousPairs, certifies 0 (priorRejected,p) zRow = true := by
  intro p hp
  simp only [previousPairs,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl <;> decide +kernel

theorem previous_compact_replay :
    compact priorRejected previousPairs zRow = PairEraseSemantic.guarded PairEraseSemantic.liveCube ++ [zRow] := by
  decide +kernel

theorem previous_batch_recovered (a : Nat → Bool) :
    (PairEraseSemantic.guarded PairEraseSemantic.liveCube ++ [zRow]).eval a = true ↔
      ∃ b : Nat → Bool, priorRejected.eval b = true ∧
        ∀ v, v ∉ PairPrefixRefute.scope previousPairs → b v = a v := by
  rw [← previous_compact_replay]
  exact compact_exact (d:=0) (by decide +kernel) previous_matches a

end CanonicalResidual.PairRowSummary.Controls
