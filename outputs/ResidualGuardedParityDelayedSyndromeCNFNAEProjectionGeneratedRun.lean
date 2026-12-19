import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionPlanRun

/-! The capped planned run returns the original mixed decision whenever it finishes. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

structure PlanProblem (I J : Type) where
  indices : List I
  allPairs : ∀ i, i ∈ indices
  names : List Nat
  net : PairNetwork I
  pairNames : CoversNames names net
  rows : ClauseNetwork J
  clauses : List J
  allClauses : ∀ j, j ∈ clauses

namespace PlanProblem

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev codec (p : PlanProblem I J) :=
  productCodec (pairCodec p.indices p.allPairs p.names p.net p.pairNames)
    (clauseCodec p.clauses p.allClauses p.rows)

abbrev machine (p : PlanProblem I J) := recordMachine p.codec

theorem machine_correct (p : PlanProblem I J) : StageCorrect p.machine :=
  recordMachine_correct p.codec (productMachine_correct
    (pairMachine_correct p.indices p.allPairs p.names p.net p.pairNames)
    (clauseMachine_correct p.clauses p.allClauses p.rows))

def seed (p : PlanProblem I J) : RecordTable I J :=
  (mixedSeed p.net p.rows p.clauses).map (p.codec.encode ∅)

theorem seed_exact (p : PlanProblem I J) : ReachableTable p.machine ∅ p.seed :=
  recordTable_exact p.codec (mixedSeed_exact p.indices p.allPairs p.names p.net p.pairNames
    p.rows p.clauses p.allClauses)

def plan (p : PlanProblem I J) (done : Finset Nat) (x : Nat) : CutPlan I J :=
  makePlan p.names p.indices p.net p.clauses p.rows done x

def plans (p : PlanProblem I J) (done : Finset Nat) : List Nat → List (CutPlan I J)
  | [] => []
  | x :: xs => p.plan done x :: p.plans (insert x done) xs

private theorem planBranches_eq (p : PlanProblem I J) (done : Finset Nat) (x : Nat)
    (s : CutState done p.net × ClauseCutState done p.rows) :
    planBranches (p.plan done x) (p.codec.encode done s) =
      [false,true].filterMap (p.machine.advance done (p.codec.encode done s) x) := by
  unfold planBranches plan
  rw [applyPlan_exact p.names p.indices p.allPairs p.net p.pairNames p.clauses p.allClauses p.rows done x false s,
    applyPlan_exact p.names p.indices p.allPairs p.net p.pairNames p.clauses p.allClauses p.rows done x true s]
  simp only [List.filterMap_cons,List.filterMap_nil]
  cases p.machine.advance done (p.codec.encode done s) x false <;>
    cases p.machine.advance done (p.codec.encode done s) x true <;> rfl

theorem extendPlanTable_eq (p : PlanProblem I J) {done : Finset Nat} {table : RecordTable I J}
    (exactTable : ReachableTable p.machine done table) (x : Nat) :
    extendPlanTable table (p.plan done x) = extendTable p.machine done table x := by
  have expand : table.flatMap (planBranches (p.plan done x)) =
      table.flatMap (fun v => [false,true].filterMap (p.machine.advance done v x)) := by
    apply List.flatMap_congr
    intro record kept
    obtain ⟨a,_,eq⟩ := (exactTable record).mp kept
    change p.codec.encode done ((productMachine
      (pairMachine p.indices p.allPairs p.names p.net p.pairNames)
      (clauseMachine p.clauses p.allClauses p.rows)).state done a) = record at eq
    rw [← eq]
    exact p.planBranches_eq done x _
  unfold extendPlanTable extendTable
  exact congrArg (@List.dedup (MixedRecord I J) (mixedRecordDecEq (I := I) (J := J))) expand

theorem runPlans_eq (p : PlanProblem I J) {done : Finset Nat} {table : RecordTable I J}
    (exactTable : ReachableTable p.machine done table) {order : List Nat}
    (unique : order.Nodup) (fresh : ∀ x ∈ order, x ∉ done) :
    runPlans (p.plans done order) table = runTable p.machine done table order := by
  induction order generalizing done table with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨notAgain,rest⟩ := List.nodup_cons.mp unique
    have new := fresh x List.mem_cons_self
    change runPlans (p.plans (insert x done) xs) (extendPlanTable table (p.plan done x)) = _
    rw [p.extendPlanTable_eq exactTable x]
    apply ih (extendTable_exact p.machine_correct exactTable new) rest
    intro y hy on
    rcases Finset.mem_insert.mp on with same | earlier
    · exact notAgain (same ▸ hy)
    · exact fresh y (List.mem_cons_of_mem _ hy) earlier

def decideCappedPlans (p : PlanProblem I J) (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat) :
    Option Bool :=
  (runCappedPlans encI encJ (cap,p.plans ∅ p.names,p.seed)).map fun table => !table.isEmpty

theorem decideCappedPlans_exact (p : PlanProblem I J) (encI : I ↪ List Bool) (encJ : J ↪ List Bool)
    {cap : Nat} {result : Bool} (unique : p.names.Nodup) (cover : CoversClauseNames p.names p.rows)
    (ok : p.decideCappedPlans encI encJ cap = some result) :
    result = true ↔ ∃ a : Assignment, NetworkAccepts p.net a ∧ ∀ j, (p.rows j).eval a = true := by
  obtain ⟨table,runEq,resultEq⟩ := Option.map_eq_some_iff.mp ok
  have tableEq := (runCappedPlans_sound runEq).trans
    (p.runPlans_eq p.seed_exact unique (fun _ _ inside => by simp at inside))
  rw [← resultEq,tableEq]
  change solveRecorded p.indices p.allPairs p.names p.net p.pairNames p.rows p.clauses p.allClauses = true ↔ _
  rw [solveRecorded_eq_solveMixed _ _ _ _ _ _ _ _ unique]
  exact solveMixed_exact _ _ _ _ _ _ _ _ unique cover

end PlanProblem

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.PlanProblem.decideCappedPlans_exact
