import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionGeneratedRun

/-! Whole schedules can be generated from ordinary lists of keyed scopes and clauses. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cslib.Logic.PL

abbrev ListedProblem (I J : Type) := List Nat × List (PairJob I) × List (ClauseJob J)

def listedComplete (done : List Nat) (pair : PairScope) : Bool :=
  done.contains pair.1 && done.contains pair.2

theorem listedComplete_eq (done : List Nat) (pair : PairScope) :
    listedComplete done pair = completePair done.toFinset pair := by
  apply Bool.eq_iff_iff.mpr
  simp [listedComplete,completePair]

def listedPending (done : List Nat) (factor : PairFactor) : PairFactor :=
  factor.filter fun pair => !listedComplete done pair

theorem listedPending_eq (done : List Nat) (factor : PairFactor) :
    listedPending done factor = todoPairs done.toFinset factor := by
  simp [listedPending,todoPairs,listedComplete_eq]

def listedActivePair (done : List Nat) (factor : PairFactor) : Bool :=
  !(factor.filter (listedComplete done)).isEmpty && !(listedPending done factor).isEmpty

theorem listedActivePair_eq {I : Type} [Fintype I] [DecidableEq I] (done : List Nat)
    (net : PairNetwork I) (i : I) :
    listedActivePair done (net i) = decide (i ∈ activeFactors done.toFinset net) := by
  apply Bool.eq_iff_iff.mpr
  simp only [listedActivePair,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,mem_activeFactors,
    Bool.eq_false_iff,listedPending_eq,donePairs]
  have completed : (net i).filter (listedComplete done) = (net i).filter (completePair done.toFinset) :=
    List.filter_congr (fun p _ => listedComplete_eq done p)
  rw [completed]
  exact and_congr (not_congr List.isEmpty_iff) (not_congr List.isEmpty_iff)

def listedBorn (done : List Nat) (x : Nat) (factor : PairFactor) : PairFactor :=
  (listedPending done factor).filter (listedComplete (x :: done))

theorem listedBorn_eq (done : List Nat) (x : Nat) (factor : PairFactor) :
    listedBorn done x factor = bornPairs done.toFinset x factor := by
  simp only [listedBorn,bornPairs,listedPending_eq]
  exact List.filter_congr (fun p _ => by
    simpa only [List.toFinset_cons] using listedComplete_eq (x :: done) p)

def listedLive {I : Type} (done : List Nat) (factors : List (PairJob I)) (v : Nat) : Bool :=
  done.contains v && factors.any fun f => (listedPending done f.2).any fun pair =>
    decide (v = pair.1 ∨ v = pair.2)

theorem listedLive_eq {I : Type} [Fintype I] (indices : List I) (all : ∀ i, i ∈ indices)
    (net : PairNetwork I) (done : List Nat) (v : Nat) :
    listedLive done (indices.map fun i => (i,net i)) v = decide (v ∈ liveNames done.toFinset net) := by
  apply Bool.eq_iff_iff.mpr
  simp only [listedLive,Bool.and_eq_true,List.contains_iff_mem,List.any_map,Function.comp_apply,
    List.any_eq_true,decide_eq_true_eq,listedPending_eq,mem_liveNames,List.mem_toFinset]
  constructor
  · rintro ⟨here,i,_,pair,used,endpoint⟩
    exact ⟨here,i,pair,used,endpoint⟩
  · rintro ⟨here,i,pair,used,endpoint⟩
    exact ⟨here,i,all i,pair,used,endpoint⟩

def listedClauseDone (done : List Nat) (row : Clause Nat) : Bool :=
  row.all fun l => done.contains l.1

theorem listedClauseDone_eq (done : List Nat) (row : Clause Nat) :
    listedClauseDone done row = clauseDone done.toFinset row := by
  apply Bool.eq_iff_iff.mpr
  simp [listedClauseDone,List.all_eq_true,clauseDone_iff]

def listedClauseActive (done : List Nat) (row : Clause Nat) : Bool :=
  (row.any fun l => done.contains l.1) && !(listedClauseDone done row)

theorem listedClauseActive_eq {J : Type} [Fintype J] [DecidableEq J] (done : List Nat)
    (rows : ClauseNetwork J) (j : J) :
    listedClauseActive done (rows j) = decide (j ∈ clauseActive done.toFinset rows) := by
  apply Bool.eq_iff_iff.mpr
  simp [listedClauseActive,clauseStarted,listedClauseDone_eq,List.any_eq_true,mem_clauseActive]

def listedPlan {I J : Type} (q : ListedProblem I J) (done : List Nat) (x : Nat) : CutPlan I J where
  name := x
  liveNames := q.1.filter (listedLive (x :: done) q.2.1)
  keepPairs := (q.2.1.filter fun f => listedActivePair (x :: done) f.2).map
    fun f => (f.1,listedBorn done x f.2)
  checkPairs := (q.2.1.filter fun f => !(listedPending done f.2).isEmpty).map
    fun f => (f.1,listedBorn done x f.2)
  keepClauses := q.2.2.filter fun j => listedClauseActive (x :: done) j.2
  checkClauses := q.2.2.filter fun j => !listedClauseDone done j.2 && listedClauseDone (x :: done) j.2

def PlanProblem.listed {I J : Type} (p : PlanProblem I J) : ListedProblem I J :=
  (p.names,p.indices.map (fun i => (i,p.net i)),p.clauses.map (fun j => (j,p.rows j)))

theorem listedPlan_eq {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) (done : List Nat) (x : Nat) :
    listedPlan p.listed done x = p.plan done.toFinset x := by
  simp only [listedPlan,PlanProblem.listed,PlanProblem.plan,makePlan]
  congr 1
  · apply List.filter_congr
    intro v _
    simpa only [List.toFinset_cons] using listedLive_eq p.indices p.allPairs p.net (x :: done) v
  · simp only [List.filter_map,List.map_map,Function.comp_def,listedBorn_eq,
      listedActivePair_eq,List.toFinset_cons]
  · simp only [List.filter_map,List.map_map,Function.comp_def,listedBorn_eq,listedPending_eq]
  · simp only [List.filter_map,Function.comp_def,listedClauseActive_eq,List.toFinset_cons]
  · simp only [List.filter_map,Function.comp_def,listedClauseDone_eq,List.toFinset_cons]

def listedPlans {I J : Type} (q : ListedProblem I J) : List (CutPlan I J) :=
  q.1.zipIdx.map fun item => listedPlan q (q.1.take item.2) item.1

private theorem listedPlans_append_eq {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) (before after : List Nat) :
    (after.zipIdx before.length).map (fun item =>
      listedPlan p.listed ((before ++ after).take item.2) item.1) =
      p.plans before.toFinset after := by
  induction after generalizing before with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons,List.map_cons,PlanProblem.plans]
    have first : (before ++ x :: xs).take before.length = before := by simp
    rw [first,listedPlan_eq]
    congr 1
    have together : before ++ x :: xs = (before ++ [x]) ++ xs := by simp
    have length : before.length+1 = (before ++ [x]).length := by simp
    have done : (before ++ [x]).toFinset = insert x before.toFinset := by
      simp [List.toFinset_append]
    simpa only [← together,← length,done] using ih (before ++ [x])

theorem listedPlans_eq {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) : listedPlans p.listed = p.plans ∅ p.names := by
  simpa only [listedPlans,PlanProblem.listed,List.nil_append,List.length_nil,List.toFinset_nil]
    using listedPlans_append_eq p [] p.names

def listedSeed {I J : Type} (q : ListedProblem I J) : RecordTable I J :=
  if q.2.2.all (fun row => !row.2.isEmpty) then [(([],[]),[])] else []

private theorem writeActive_empty {K V : Type} [DecidableEq K] (active : Finset K) (read : ↥active → V)
    (indices : List K) (empty : ∀ k : K, k ∉ active) :
    writeActive active read indices = [] := by
  induction indices with
  | nil => rfl
  | cons k rest ih =>
    have absent := empty k
    simpa [writeActive,absent] using ih

theorem listedSeed_eq {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) : listedSeed p.listed = p.seed := by
  have noNames (v : Nat) : v ∉ liveNames ∅ p.net := by
    intro on
    exact Finset.notMem_empty _ (mem_liveNames.mp on).1
  have noPairs (i : I) : i ∉ activeFactors ∅ p.net := by
    intro on
    exact (mem_activeFactors.mp on).1 (List.filter_eq_nil_iff.mpr (fun pair _ => by simp [completePair]))
  have noRows (j : J) : j ∉ clauseActive ∅ p.rows := by
    intro on
    have started := (mem_clauseActive.mp on).1
    simp [clauseStarted] at started
  have empty : p.codec.encode ∅ (cutState ∅ p.net (fun _ => false),
      clausesState ∅ p.rows (fun _ => false)) = (([],[]),[]) := by
    change ((writeActive _ _ p.names,writeActive _ _ p.indices),writeActive _ _ p.clauses) = _
    rw [writeActive_empty _ _ _ noNames,writeActive_empty _ _ _ noPairs,writeActive_empty _ _ _ noRows]
  simp only [listedSeed,PlanProblem.listed,List.all_map,Function.comp_def,PlanProblem.seed,
    mixedSeed,nonemptyClauses]
  let packed : CutState ∅ p.net × ClauseCutState ∅ p.rows → MixedRecord I J := p.codec.encode ∅
  let base := (cutState ∅ p.net (fun _ => false),clausesState ∅ p.rows (fun _ => false))
  have packedBase : packed base = (([],[]),[]) := empty
  let check := p.clauses.all fun j => !(p.rows j).isEmpty
  change (if check then [(([],[]),[])] else []) = (if check then [base] else []).map packed
  by_cases ok : check = true <;> simp [ok,packedBase]

def decideListedCapped {I J : Type} [DecidableEq I] [DecidableEq J]
    (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (q : Nat × ListedProblem I J) : Option Bool :=
  (runCappedPlans encI encJ (q.1,listedPlans q.2,listedSeed q.2)).map (fun table => !table.isEmpty)

theorem decideListedCapped_eq {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (p : PlanProblem I J) (encI : I ↪ List Bool) (encJ : J ↪ List Bool) (cap : Nat) :
    decideListedCapped encI encJ (cap,p.listed) = p.decideCappedPlans encI encJ cap := by
  rw [decideListedCapped,listedPlans_eq,listedSeed_eq]
  rfl

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.listedPlans_eq
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.decideListedCapped_eq
