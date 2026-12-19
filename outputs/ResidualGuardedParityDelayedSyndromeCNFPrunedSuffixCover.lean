import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionDominanceCapped

/-! The actual pruned clause tables are covers of all accepting suffixes. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open Cslib.Logic.PL

variable {J : Type} [Fintype J] [DecidableEq J]

private theorem read_active_flag (p : PlanProblem (Fin 0) J) (done : Finset Nat)
    (a : Assignment) {k : J} (active : k ∈ clauseActive done p.rows) :
    readRecord k false (p.machine.state done a).2 = clauseSeen done (p.rows k) a :=
  read_writeActive _ _ _ ⟨k,active⟩ (p.allClauses k)

theorem PlanProblem.dominates_clause_suffix (p : PlanProblem (Fin 0) J) (done : Finset Nat)
    {better worse after : Assignment}
    (good : p.machine.good done better)
    (dom : RecordDominates (p.machine.state done better) (p.machine.state done worse))
    (accepted : ∀ k, (p.rows k).eval (stitch done worse after) = true) :
    ∀ k, (p.rows k).eval (stitch done better after) = true := by
  intro k
  apply (Clause.eval_eq_true_iff ..).mpr
  cases closed : clauseDone done (p.rows k) with
  | true =>
    have yes := (Clause.eval_eq_true_iff ..).mp (good.2 k closed)
    obtain ⟨l,used,bit⟩ := yes
    exact ⟨l,used,by simpa [stitch,clauseDone_iff.mp closed l used] using bit⟩
  | false =>
    obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp (accepted k)
    by_cases seen : l.1 ∈ done
    · have active : k ∈ clauseActive done p.rows :=
        mem_clauseActive.mpr ⟨List.any_eq_true.mpr ⟨l,used,decide_eq_true seen⟩,closed⟩
      have oldFlag : clauseSeen done (p.rows k) worse = true :=
        clauseSeen_iff.mpr ⟨l,used,seen,by simpa [stitch,seen] using bit⟩
      have forward := dom.2.2 k
      rw [read_active_flag p done worse active,read_active_flag p done better active] at forward
      obtain ⟨q,inRow,read,holds⟩ := clauseSeen_iff.mp (forward oldFlag)
      exact ⟨q,inRow,by simpa [stitch,read] using holds⟩
    · exact ⟨l,used,by simpa only [stitch,ite_eq_right seen] using bit⟩

theorem PlanProblem.pruned_clause_suffix_cover (p : PlanProblem (Fin 0) J) (order : List Nat)
    (unique : order.Nodup) :
    ∃ histories : List Assignment,
      histories.length = (runPrunedPlans (p.plans ∅ order) p.seed).length ∧
      ∀ before after : Assignment,
        (∀ k, (p.rows k).eval (stitch (finish ∅ order) before after) = true) →
        ∃ saved ∈ histories, ∀ k, (p.rows k).eval (stitch (finish ∅ order) saved after) = true := by
  classical
  let done := finish ∅ order
  let full := runPlans (p.plans ∅ order) p.seed
  let kept := runPrunedPlans (p.plans ∅ order) p.seed
  have fresh : ∀ x ∈ order, x ∉ (∅ : Finset Nat) := by simp
  have exactTable : ReachableTable p.machine done full := by
    dsimp only [full]
    rw [p.runPlans_eq p.seed_exact unique fresh]
    exact runTable_exact p.machine_correct p.seed_exact unique fresh
  have cover : DominanceCover kept full := runPrunedPlans_cover _ _
  have witnesses (r : {r // r ∈ kept}) :
      ∃ a, p.machine.good done a ∧ p.machine.state done a = r.val :=
    (exactTable r.val).mp (cover.subset r.property)
  choose select valid represents using witnesses
  refine ⟨kept.attach.map select,by simp [kept],fun before after model => ?_⟩
  have start : p.machine.good done before := by
    change HistoryOK done p.net before ∧ ClausesOK done p.rows before
    refine ⟨fun i => Fin.elim0 i,fun k closed => ?_⟩
    obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp (model k)
    have seen : l.1 ∈ finish ∅ order := clauseDone_iff.mp closed l used
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simpa only [stitch,ite_eq_left seen] using bit⟩
  have found := (exactTable _).mpr ⟨before,start,rfl⟩
  obtain ⟨record,retained,dom⟩ := cover.covers _ found
  let item : {r // r ∈ kept} := ⟨record,retained⟩
  refine ⟨select item,List.mem_map.mpr ⟨item,List.mem_attach ..,rfl⟩,?_⟩
  apply p.dominates_clause_suffix done (valid item) _ model
  exact (represents item).symm ▸ dom

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.PlanProblem.pruned_clause_suffix_cover
