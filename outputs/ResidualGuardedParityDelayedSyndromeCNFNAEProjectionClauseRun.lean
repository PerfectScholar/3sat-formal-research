import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionRun

/-! An untouched clause needs one saved satisfaction bit while its variables are being assigned. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open Cslib.Logic.PL

abbrev ClauseNetwork (J : Type) := J → Clause Nat

def clauseDone (done : Finset Nat) (row : Clause Nat) : Bool :=
  row.all fun l => decide (l.1 ∈ done)

def clauseStarted (done : Finset Nat) (row : Clause Nat) : Bool :=
  row.any fun l => decide (l.1 ∈ done)

def clauseSeen (done : Finset Nat) (row : Clause Nat) (a : Assignment) : Bool :=
  row.any fun l => decide (l.1 ∈ done) && Literal.eval a l

theorem clauseSeen_iff {done : Finset Nat} {row : Clause Nat} {a : Assignment} :
    clauseSeen done row a = true ↔ ∃ l ∈ row, l.1 ∈ done ∧ a l.1 = l.2 := by
  simp only [clauseSeen,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,Literal.eval_eq_true_iff]

theorem clauseDone_iff {done : Finset Nat} {row : Clause Nat} :
    clauseDone done row = true ↔ ∀ l ∈ row, l.1 ∈ done := by
  simp only [clauseDone,List.all_eq_true,decide_eq_true_eq]

theorem clauseDone_mono {done later : Finset Nat} (sub : done ⊆ later) {row : Clause Nat}
    (complete : clauseDone done row = true) : clauseDone later row = true :=
  clauseDone_iff.mpr fun l hl => sub (clauseDone_iff.mp complete l hl)

theorem clauseSeen_final {done : Finset Nat} {row : Clause Nat} (complete : clauseDone done row = true)
    (a : Assignment) : clauseSeen done row a = row.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [clauseSeen_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,_,ok⟩
    exact ⟨l,hl,ok⟩
  · rintro ⟨l,hl,ok⟩
    exact ⟨l,hl,clauseDone_iff.mp complete l hl,ok⟩

theorem clauseSeen_insert (done : Finset Nat) (row : Clause Nat) (a : Assignment) (x : Nat)
    (fresh : x ∉ done) (bit : Bool) :
    clauseSeen (insert x done) row (Function.update a x bit) =
      (clauseSeen done row a || row.contains (x,bit)) := by
  apply Bool.eq_iff_iff.mpr
  rw [clauseSeen_iff,Bool.or_eq_true,clauseSeen_iff,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨v,sign⟩,used,inScope,value⟩
    change v ∈ insert x done at inScope
    rcases Finset.mem_insert.mp inScope with rfl | previous
    · have same : bit = sign := by simpa using value
      exact .inr (same.symm ▸ used)
    · have apart : v ≠ x := fun eq => fresh (eq ▸ previous)
      rw [Function.update_of_ne apart] at value
      exact .inl ⟨(v,sign),used,previous,value⟩
  · rintro (⟨⟨v,sign⟩,used,inScope,value⟩ | present)
    · have apart : v ≠ x := fun eq => fresh (eq ▸ inScope)
      exact ⟨(v,sign),used,Finset.mem_insert_of_mem inScope,
        (Function.update_of_ne apart bit a).trans value⟩
    · exact ⟨(x,bit),present,Finset.mem_insert_self ..,Function.update_self ..⟩

def clauseActive {J : Type} [Fintype J] (done : Finset Nat) (net : ClauseNetwork J) : Finset J :=
  Finset.univ.filter fun i => clauseStarted done (net i) = true ∧ clauseDone done (net i) = false

theorem mem_clauseActive {J : Type} [Fintype J] {done : Finset Nat} {net : ClauseNetwork J} {i : J} :
    i ∈ clauseActive done net ↔ clauseStarted done (net i) = true ∧ clauseDone done (net i) = false := by
  simp [clauseActive]

abbrev ClauseCutState {J : Type} [Fintype J] (done : Finset Nat) (net : ClauseNetwork J) :=
  ↥(clauseActive done net) → Bool

def clausesState {J : Type} [Fintype J] (done : Finset Nat) (net : ClauseNetwork J) (a : Assignment) :
    ClauseCutState done net :=
  fun i => clauseSeen done (net i.val) a

def ClausesOK {J : Type} (done : Finset Nat) (net : ClauseNetwork J) (a : Assignment) : Prop :=
  ∀ i, clauseDone done (net i) = true → (net i).eval a = true

def clauseKey {J : Type} [Fintype J] [DecidableEq J] (indices : List J) (done : Finset Nat)
    (net : ClauseNetwork J) (s : ClauseCutState done net) : List Bool :=
  (indices.filter fun i => decide (i ∈ clauseActive done net)).map
    (fun i => if seen : i ∈ clauseActive done net then s ⟨i,seen⟩ else false)

theorem clauseKey_injective {J : Type} [Fintype J] [DecidableEq J] (indices : List J) (cover : ∀ i, i ∈ indices)
    (done : Finset Nat) (net : ClauseNetwork J) : Function.Injective (clauseKey indices done net) := by
  intro a b eq
  funext i
  have used : i.val ∈ indices.filter (fun i => decide (i ∈ clauseActive done net)) :=
    List.mem_filter.mpr ⟨cover i.val,decide_eq_true i.property⟩
  have same := List.map_eq_map_iff.mp eq i.val used
  simpa only [dite_eq_left i.property] using same

def nextClauseFlag {J : Type} [Fintype J] [DecidableEq J] (done : Finset Nat) (net : ClauseNetwork J)
    (s : ClauseCutState done net) (x : Nat) (bit : Bool) (i : J) : Bool :=
  (if seen : i ∈ clauseActive done net then s ⟨i,seen⟩ else false) || (net i).contains (x,bit)

theorem nextClauseFlag_exact {J : Type} [Fintype J] [DecidableEq J] (done : Finset Nat)
    (net : ClauseNetwork J) (a : Assignment) (x : Nat) (fresh : x ∉ done) (bit : Bool) (i : J)
    (unfinished : clauseDone done (net i) = false) :
    nextClauseFlag done net (clausesState done net a) x bit i =
      clauseSeen (insert x done) (net i) (Function.update a x bit) := by
  rw [clauseSeen_insert done (net i) a x fresh bit]
  unfold nextClauseFlag
  by_cases active : i ∈ clauseActive done net
  · simp [active,clausesState]
  · have off : clauseSeen done (net i) a = false := by
      apply Bool.eq_false_of_not_eq_true
      intro yes
      obtain ⟨l,hl,read,_⟩ := clauseSeen_iff.mp yes
      have on : clauseStarted done (net i) = true :=
        List.any_eq_true.mpr ⟨l,hl,decide_eq_true read⟩
      exact active (mem_clauseActive.mpr ⟨on,unfinished⟩)
    simp [active,off]

private theorem was_unfinished (done : Finset Nat) (row : Clause Nat) (x : Nat)
    (unfinished : clauseDone (insert x done) row = false) : clauseDone done row = false := by
  apply Bool.eq_false_of_not_eq_true
  intro old
  have now := clauseDone_mono (Finset.subset_insert x done) old
  rw [unfinished] at now
  cases now

def nextClausesState {J : Type} [Fintype J] [DecidableEq J] (done : Finset Nat) (net : ClauseNetwork J)
    (s : ClauseCutState done net) (x : Nat) (bit : Bool) : ClauseCutState (insert x done) net :=
  fun i => nextClauseFlag done net s x bit i.val

theorem nextClausesState_exact {J : Type} [Fintype J] [DecidableEq J] (done : Finset Nat)
    (net : ClauseNetwork J) (a : Assignment) (x : Nat) (fresh : x ∉ done) (bit : Bool) :
    nextClausesState done net (clausesState done net a) x bit =
      clausesState (insert x done) net (Function.update a x bit) := by
  funext i
  exact nextClauseFlag_exact done net a x fresh bit i.val
    (was_unfinished done (net i.val) x (mem_clauseActive.mp i.property).2)

def nextClausesCheck {J : Type} [Fintype J] [DecidableEq J] (indices : List J) (done : Finset Nat)
    (net : ClauseNetwork J) (s : ClauseCutState done net) (x : Nat) (bit : Bool) : Bool :=
  indices.all fun i => clauseDone done (net i) || !(clauseDone (insert x done) (net i)) ||
    nextClauseFlag done net s x bit i

theorem nextClausesCheck_exact {J : Type} [Fintype J] [DecidableEq J]
    (indices : List J) (cover : ∀ i, i ∈ indices) (done : Finset Nat)
    (net : ClauseNetwork J) (a : Assignment) (prior : ClausesOK done net a)
    (x : Nat) (fresh : x ∉ done) (bit : Bool) :
    nextClausesCheck indices done net (clausesState done net a) x bit = true ↔
      ClausesOK (insert x done) net (Function.update a x bit) := by
  have perClause (i : J) :
      (clauseDone done (net i) || !(clauseDone (insert x done) (net i)) ||
        nextClauseFlag done net (clausesState done net a) x bit i) = true ↔
      clauseDone (insert x done) (net i) = true → (net i).eval (Function.update a x bit) = true := by
    cases new : clauseDone (insert x done) (net i)
    · simp
    · cases old : clauseDone done (net i)
      · rw [nextClauseFlag_exact done net a x fresh bit i old,clauseSeen_final new]
        simp
      · have held : (net i).eval (Function.update a x bit) = true := by
          obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp (prior i old)
          have off : l.1 ≠ x := fun eq => fresh (eq ▸ (clauseDone_iff.mp old l hl))
          exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Function.update_of_ne off bit a).trans truth⟩
        simp [held]
  simp only [nextClausesCheck,List.all_eq_true]
  exact ⟨fun ok i => (perClause i).mp (ok i (cover i)),fun ok i _ => (perClause i).mpr (ok i)⟩

def clauseMachine {J : Type} [Fintype J] [DecidableEq J] (indices : List J) (cover : ∀ i, i ∈ indices)
    (net : ClauseNetwork J) : StageMachine where
  State := fun done => ClauseCutState done net
  state := fun done => clausesState done net
  good := fun done => ClausesOK done net
  decideEqual := fun done => decideByKey _ (clauseKey_injective indices cover done net)
  advance := fun done s x bit =>
    if nextClausesCheck indices done net s x bit then some (nextClausesState done net s x bit) else none

theorem clauseMachine_correct {J : Type} [Fintype J] [DecidableEq J]
    (indices : List J) (cover : ∀ i, i ∈ indices) (net : ClauseNetwork J) :
    StageCorrect (clauseMachine indices cover net) := by
  refine ⟨?_,?_⟩
  · intro early late a sub ok i complete
    exact ok i (clauseDone_mono sub complete)
  intro done a x bit out fresh prior
  have check := nextClausesCheck_exact indices cover done net a prior x fresh bit
  unfold clauseMachine
  dsimp only
  rw [nextClausesState_exact done net a x fresh bit]
  cases result : nextClausesCheck indices done net (clausesState done net a) x bit <;>
    simp [result,← check]
  exact ⟨Option.some.inj,congrArg some⟩

theorem clausesOK_empty_iff {J : Type} (net : ClauseNetwork J) (a : Assignment) :
    ClausesOK ∅ net a ↔ ∀ i, net i ≠ [] := by
  have empty (row : Clause Nat) : clauseDone ∅ row = true ↔ row = [] := by
    cases row <;> simp [clauseDone]
  constructor
  · intro ok i absent
    have bad := ok i ((empty _).mpr absent)
    simp [absent,Clause.eval] at bad
  · exact fun present i done => (present i ((empty _).mp done)).elim

theorem clausesState_empty_eq {J : Type} [Fintype J] (net : ClauseNetwork J) (a b : Assignment) :
    clausesState ∅ net a = clausesState ∅ net b := by
  funext v
  have no : clauseStarted ∅ (net v.val) = false := by simp [clauseStarted]
  have yes := (mem_clauseActive.mp v.property).1
  rw [no] at yes
  cases yes

theorem clausesOK_final {J : Type} (done : Finset Nat) (net : ClauseNetwork J) (a : Assignment)
    (cover : ∀ i (l : Literal Nat), l ∈ net i → l.1 ∈ done) :
    ClausesOK done net a ↔ ∀ i, (net i).eval a = true :=
  ⟨fun ok i => ok i (clauseDone_iff.mpr (cover i)),fun ok i _ => ok i⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.clauseMachine_correct
