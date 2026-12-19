import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionRecordRun

/-! The cut determines which tests and writes a transition performs, independently of the state. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open Cslib.Logic.PL

abbrev MixedRecord (I J : Type) := PairRecord I × List (J × Bool)
abbrev PairJob (I : Type) := I × PairFactor
abbrev ClauseJob (J : Type) := J × Clause Nat

structure CutPlan (I J : Type) where
  name : Nat
  liveNames : List Nat
  keepPairs : List (PairJob I)
  checkPairs : List (PairJob I)
  keepClauses : List (ClauseJob J)
  checkClauses : List (ClauseJob J)

def stepRead (old : List (Nat × Bool)) (x : Nat) (bit : Bool) (v : Nat) : Bool :=
  if v = x then bit else readRecord v false old

def stepPair {I : Type} [DecidableEq I] (old : PairRecord I) (x : Nat) (bit : Bool)
    (job : PairJob I) : PairBits :=
  mergeDemands (readRecord job.1 (false,false) old.2)
    (demands (job.2.map (readScope (stepRead old.1 x bit))))

def stepClause {J : Type} [DecidableEq J] (old : List (J × Bool)) (x : Nat) (bit : Bool)
    (job : ClauseJob J) : Bool :=
  readRecord job.1 false old || job.2.contains (x,bit)

def pairAllows {I : Type} [DecidableEq I] (old : PairRecord I) (x : Nat) (bit : Bool)
    (job : PairJob I) : Bool :=
  let flags := stepPair old x bit job
  !(flags.1 && flags.2)

def applyPlan {I J : Type} [DecidableEq I] [DecidableEq J] (plan : CutPlan I J)
    (old : MixedRecord I J) (bit : Bool) : Option (MixedRecord I J) :=
  if plan.checkPairs.all (pairAllows old.1 plan.name bit) &&
      plan.checkClauses.all (stepClause old.2 plan.name bit) then
    some ((plan.liveNames.map fun v => (v,stepRead old.1.1 plan.name bit v),
      plan.keepPairs.map fun job => (job.1,stepPair old.1 plan.name bit job)),
      plan.keepClauses.map fun job => (job.1,stepClause old.2 plan.name bit job))
  else none

def makePlan {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (names : List Nat) (indices : List I) (net : PairNetwork I)
    (clauses : List J) (rows : ClauseNetwork J) (done : Finset Nat) (x : Nat) : CutPlan I J where
  name := x
  liveNames := names.filter fun v => decide (v ∈ liveNames (insert x done) net)
  keepPairs := (indices.filter fun i => decide (i ∈ activeFactors (insert x done) net)).map
    fun i => (i,bornPairs done x (net i))
  checkPairs := (indices.filter fun i => !(todoPairs done (net i)).isEmpty).map
    fun i => (i,bornPairs done x (net i))
  keepClauses := (clauses.filter fun j => decide (j ∈ clauseActive (insert x done) rows)).map
    fun j => (j,rows j)
  checkClauses := (clauses.filter fun j => !clauseDone done (rows j) && clauseDone (insert x done) (rows j)).map
    fun j => (j,rows j)

private theorem read_writeActive_all {K V : Type} [DecidableEq K] (active : Finset K) (read : ↥active → V)
    (fallback : V) (indices : List K) (cover : ∀ i : ↥active, i.val ∈ indices) (key : K) :
    readRecord key fallback (writeActive active read indices) =
      if h : key ∈ active then read ⟨key,h⟩ else fallback := by
  by_cases on : key ∈ active
  · rw [dite_eq_left on]
    exact read_writeActive active read fallback ⟨key,on⟩ (cover ⟨key,on⟩)
  · rw [dite_eq_right on]
    have absent (xs : List K) : readRecord key fallback (writeActive active read xs) = fallback := by
      induction xs with
      | nil => rfl
      | cons v rest ih =>
        by_cases present : v ∈ active
        · have apart : v ≠ key := fun eq => on (eq ▸ present)
          simpa [writeActive,readRecord,present,apart] using ih
        · simpa [writeActive,present] using ih
    exact absent indices

private theorem map_active_keys {K V : Type} [DecidableEq K] (active : Finset K)
    (read : ↥active → V) (indices : List K) (f : K → V)
    (agree : ∀ k : ↥active, f k.val = read k) :
    ((indices.filter fun k => decide (k ∈ active)).map fun k => (k,f k)) =
      writeActive active read indices := by
  induction indices with
  | nil => rfl
  | cons key tail ih =>
    simp only [writeActive] at ih
    by_cases h : key ∈ active
    · simp [writeActive,h,agree ⟨key,h⟩,ih]
    · simp [writeActive,h,ih]

private theorem live_covered {I : Type} [Fintype I] {done : Finset Nat} {names : List Nat}
    {net : PairNetwork I} (cover : CoversNames names net) (v : ↥(liveNames done net)) :
    v.val ∈ names := by
  obtain ⟨_,i,p,used,found⟩ := mem_liveNames.mp v.property
  obtain ⟨left,right⟩ := cover i p (mem_todoPairs.mp used).1
  rcases found with h | h
  · rw [h]
    exact left
  · rw [h]
    exact right

theorem applyPlan_exact {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (names : List Nat) (indices : List I) (allPairs : ∀ i, i ∈ indices) (net : PairNetwork I)
    (cover : CoversNames names net) (clauses : List J) (allClauses : ∀ j, j ∈ clauses)
    (rows : ClauseNetwork J) (done : Finset Nat) (x : Nat) (bit : Bool)
    (old : CutState done net × ClauseCutState done rows) :
    let codec := productCodec (pairCodec indices allPairs names net cover) (clauseCodec clauses allClauses rows)
    applyPlan (makePlan names indices net clauses rows done x) (codec.encode done old) bit =
      (recordMachine codec).advance done (codec.encode done old) x bit := by
  dsimp only
  let codec := productCodec (pairCodec indices allPairs names net cover) (clauseCodec clauses allClauses rows)
  let record := codec.encode done old
  have read (v : Nat) : stepRead record.1.1 x bit v = valueAtNext done net old.1 x bit v := by
    unfold stepRead valueAtNext
    change (if v = x then bit else readRecord v false (writeActive (liveNames done net) old.1.1 names)) = _
    rw [read_writeActive_all _ _ _ _ (live_covered cover)]
  have flags (i : I) : stepPair record.1 x bit (i,bornPairs done x (net i)) =
      nextFlags done net old.1 x bit i := by
    have saved := read_writeActive_all (activeFactors done net) old.1.2 (false,false) indices
      (fun k => allPairs k.val) i
    change mergeDemands (readRecord i (false,false) (writeActive (activeFactors done net) old.1.2 indices))
      (demands ((bornPairs done x (net i)).map (readScope (stepRead record.1.1 x bit)))) = _
    rw [saved,show stepRead record.1.1 x bit = valueAtNext done net old.1 x bit from funext read]
    rfl
  have rowFlag (j : J) : stepClause record.2 x bit (j,rows j) = nextClauseFlag done rows old.2 x bit j := by
    have saved := read_writeActive_all (clauseActive done rows) old.2 false clauses (fun k => allClauses k.val) j
    change (readRecord j false (writeActive (clauseActive done rows) old.2 clauses) ||
      (rows j).contains (x,bit)) = _
    rw [saved]
    rfl
  have pairCheck : (makePlan names indices net clauses rows done x).checkPairs.all
      (pairAllows record.1 x bit) = nextCheck indices done net old.1 x bit := by
    simp only [makePlan,List.all_map,List.all_filter,Function.comp_apply,pairAllows,flags,nextCheck]
    apply List.all_congr rfl
    intro i
    cases (todoPairs done (net i)).isEmpty <;> rfl
  have rowCheck : (makePlan names indices net clauses rows done x).checkClauses.all
      (stepClause record.2 x bit) = nextClausesCheck clauses done rows old.2 x bit := by
    simp only [makePlan,List.all_map,List.all_filter,Function.comp_apply,rowFlag,nextClausesCheck]
    apply List.all_congr rfl
    intro j
    cases clauseDone done (rows j) <;> cases clauseDone (insert x done) (rows j) <;> rfl
  have keptNames : ((makePlan names indices net clauses rows done x).liveNames.map
      fun v => (v,stepRead record.1.1 x bit v)) =
      writeActive (liveNames (insert x done) net) (nextState done net old.1 x bit).1 names :=
    map_active_keys _ _ _ _ (fun v => read v.val)
  have keptPairs : ((makePlan names indices net clauses rows done x).keepPairs.map
      fun job => (job.1,stepPair record.1 x bit job)) =
      writeActive (activeFactors (insert x done) net) (nextState done net old.1 x bit).2 indices := by
    simp only [makePlan,List.map_map]
    exact map_active_keys _ _ _ _ (fun i => flags i.val)
  have keptRows : ((makePlan names indices net clauses rows done x).keepClauses.map
      fun job => (job.1,stepClause record.2 x bit job)) =
      writeActive (clauseActive (insert x done) rows) (nextClausesState done rows old.2 x bit) clauses := by
    simp only [makePlan,List.map_map]
    exact map_active_keys _ _ _ _ (fun j => rowFlag j.val)
  change applyPlan (makePlan names indices net clauses rows done x) record bit =
    (recordMachine codec).advance done (codec.encode done old) x bit
  unfold applyPlan recordMachine
  dsimp only
  rw [codec.decode_encode done old]
  change (if (makePlan names indices net clauses rows done x).checkPairs.all (pairAllows record.1 x bit) &&
      (makePlan names indices net clauses rows done x).checkClauses.all (stepClause record.2 x bit) then
       some (((makePlan names indices net clauses rows done x).liveNames.map
          fun v => (v,stepRead record.1.1 x bit v),
         (makePlan names indices net clauses rows done x).keepPairs.map fun job => (job.1,stepPair record.1 x bit job)),
         (makePlan names indices net clauses rows done x).keepClauses.map fun job => (job.1,stepClause record.2 x bit job))
      else none) =
    ((advanceCut indices done net old.1 x bit).bind (fun l =>
      (if nextClausesCheck clauses done rows old.2 x bit then some (nextClausesState done rows old.2 x bit)
        else none).map fun r => (l,r))).map (codec.encode (insert x done))
  rw [pairCheck,rowCheck,keptNames,keptPairs,keptRows]
  unfold advanceCut
  cases nextCheck indices done net old.1 x bit <;> cases nextClausesCheck clauses done rows old.2 x bit <;> rfl

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.applyPlan_exact
