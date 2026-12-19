import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionGeneratedRun
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionPrunedRun

/-! Independent clause flags give exponentially many rows that a single history can dominate. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open Cslib.Logic.PL

def disjointOrProblem (n : Nat) : PlanProblem (Fin 0) (Fin n) where
  indices := []
  allPairs := by intro i; exact Fin.elim0 i
  names := List.range n ++ (List.range n).map (n+·)
  net := Fin.elim0
  pairNames := by intro i; exact Fin.elim0 i
  rows := fun i => [(i.val,true),(n+i.val,true)]
  clauses := List.finRange n
  allClauses := by intro i; simp

def disjointOrPrefix (n : Nat) : List (CutPlan (Fin 0) (Fin n)) :=
  (disjointOrProblem n).plans ∅ (List.range n)

theorem PlanProblem.plans_append {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) (done : Finset Nat) (first rest : List Nat) :
    p.plans done (first ++ rest) = p.plans done first ++ p.plans (finish done first) rest := by
  induction first generalizing done with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,PlanProblem.plans,finish,ih]

theorem disjointOr_prefix_of_schedule (n : Nat) :
    ∃ rest, (disjointOrProblem n).plans ∅ (disjointOrProblem n).names = disjointOrPrefix n ++ rest := by
  exact ⟨(disjointOrProblem n).plans (finish ∅ (List.range n)) ((List.range n).map (n+·)),
    (disjointOrProblem n).plans_append ∅ (List.range n) ((List.range n).map (n+·))⟩

abbrev disjointDone (n : Nat) := finish ∅ (List.range n)

theorem mem_disjointDone {n v : Nat} : v ∈ disjointDone n ↔ v < n := by
  simp [mem_finish]

private theorem disjoint_active {n : Nat} (i : Fin n) :
    i ∈ clauseActive (disjointDone n) (disjointOrProblem n).rows := by
  apply mem_clauseActive.mpr
  constructor
  · apply List.any_eq_true.mpr
    exact ⟨(i.val,true),by simp [disjointOrProblem],decide_eq_true (mem_disjointDone.mpr i.isLt)⟩
  · apply Bool.eq_false_of_not_eq_true
    intro closed
    have seen := clauseDone_iff.mp closed (n+i.val,true) (by simp [disjointOrProblem])
    have impossible := mem_disjointDone.mp seen
    omega

private theorem disjoint_history_good (n : Nat) (a : Assignment) :
    (disjointOrProblem n).machine.good (disjointDone n) a := by
  change HistoryOK (disjointDone n) (disjointOrProblem n).net a ∧ ClausesOK (disjointDone n) (disjointOrProblem n).rows a
  constructor
  · intro i
    exact Fin.elim0 i
  · intro i done
    have openRow := (mem_clauseActive.mp (disjoint_active i)).2
    rw [done] at openRow
    cases openRow

def disjointAssignment {n : Nat} (bits : Fin n → Bool) : Assignment :=
  fun v => if h : v < n then bits ⟨v,h⟩ else false

private theorem disjoint_flag {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    clauseSeen (disjointDone n) ((disjointOrProblem n).rows i) (disjointAssignment bits) = bits i := by
  have late : ¬ n+i.val < n := by omega
  simp [clauseSeen,disjointOrProblem,disjointAssignment,mem_disjointDone,i.isLt,late,Literal.eval]

private theorem disjoint_readFlag {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    readRecord i false ((disjointOrProblem n).machine.state (disjointDone n) (disjointAssignment bits)).2 = bits i := by
  let p := disjointOrProblem n
  change readRecord i false (writeActive (clauseActive (disjointDone n) p.rows)
      (clausesState (disjointDone n) p.rows (disjointAssignment bits)) p.clauses) = bits i
  exact (read_writeActive _ _ _ ⟨i,disjoint_active i⟩ (p.allClauses i)).trans (disjoint_flag bits i)

private theorem disjoint_prefix_exact (n : Nat) :
    ReachableTable (disjointOrProblem n).machine (disjointDone n)
      (runPlans (disjointOrPrefix n) (disjointOrProblem n).seed) := by
  let p := disjointOrProblem n
  have fresh : ∀ v ∈ List.range n, v ∉ (∅ : Finset Nat) := by simp
  rw [disjointOrPrefix,p.runPlans_eq p.seed_exact List.nodup_range fresh]
  exact runTable_exact p.machine_correct p.seed_exact List.nodup_range fresh

theorem disjointOr_full_table_lower (n : Nat) :
    2^n ≤ (runPlans (disjointOrPrefix n) (disjointOrProblem n).seed).length := by
  classical
  let p := disjointOrProblem n
  let table := runPlans (disjointOrPrefix n) p.seed
  let pack (bits : Fin n → Bool) := p.machine.state (disjointDone n) (disjointAssignment bits)
  have present (bits : Fin n → Bool) : pack bits ∈ table :=
    (disjoint_prefix_exact n _).mpr ⟨disjointAssignment bits,disjoint_history_good ..,rfl⟩
  let inject (bits : Fin n → Bool) : ↥table.toFinset := ⟨pack bits,List.mem_toFinset.mpr (present bits)⟩
  have different : Function.Injective inject := by
    intro a b same
    funext i
    have eq : pack a = pack b := congrArg Subtype.val same
    exact (disjoint_readFlag a i).symm.trans
      ((congrArg (fun r : MixedRecord (Fin 0) (Fin n) => readRecord i false r.2) eq).trans (disjoint_readFlag b i))
  have count := (Nat.card_le_card_of_injective inject different).trans
    (show Nat.card ↥table.toFinset ≤ table.length by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      exact List.toFinset_card_le table)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,table] using count

private theorem no_disjoint_pair_information {n : Nat} (done : Finset Nat) (a b : Assignment) :
    cutState done (disjointOrProblem n).net a = cutState done (disjointOrProblem n).net b := by
  apply Prod.ext
  · funext v
    obtain ⟨_,i,_,_,_⟩ := mem_liveNames.mp v.property
    exact Fin.elim0 i
  · funext i
    exact Fin.elim0 i.val

theorem disjointOr_pruned_singleton (n : Nat) :
    (runPrunedPlans (disjointOrPrefix n) (disjointOrProblem n).seed).length = 1 := by
  let p := disjointOrProblem n
  let full := runPlans (disjointOrPrefix n) p.seed
  let pruned := runPrunedPlans (disjointOrPrefix n) p.seed
  let a : Assignment := disjointAssignment (fun _ : Fin n => true)
  let allSatisfied := p.machine.state (disjointDone n) a
  have present : allSatisfied ∈ full :=
    (disjoint_prefix_exact n _).mpr ⟨a,disjoint_history_good n a,rfl⟩
  have dominant (r : MixedRecord (Fin 0) (Fin n)) (used : r ∈ full) : RecordDominates allSatisfied r := by
    obtain ⟨b,_,rfl⟩ := (disjoint_prefix_exact n r).mp used
    refine ⟨?_,fun i => Fin.elim0 i,fun j _ => disjoint_readFlag (fun _ : Fin n => true) j⟩
    have pairSame := no_disjoint_pair_information (n := n) (disjointDone n) a b
    exact congrArg (fun s => ((pairCodec p.indices p.allPairs p.names p.net p.pairNames).encode
      (disjointDone n) s).1) pairSame
  have cover := runPrunedPlans_cover (disjointOrPrefix n) p.seed
  obtain ⟨above,kept,larger⟩ := cover.covers allSatisfied present
  exact (runPrunedPlans_antichain (disjointOrPrefix n) p.seed).length_eq_one_of_top above kept
    (fun r used => larger.trans (dominant r (cover.subset used)))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.disjointOr_full_table_lower
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.disjointOr_pruned_singleton
