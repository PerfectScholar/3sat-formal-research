import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionPairRun
import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionClauseRun

/-! The same assignment stream updates projected pair factors and untouched clauses. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open Cslib.Logic.PL

def CoversClauseNames {J : Type} (order : List Nat) (clauses : ClauseNetwork J) : Prop :=
  ∀ j (l : Literal Nat), l ∈ clauses j → l.1 ∈ order

def nonemptyClauses {J : Type} (indices : List J) (clauses : ClauseNetwork J) : Bool :=
  indices.all fun i => !(clauses i).isEmpty

theorem nonemptyClauses_exact {J : Type} (indices : List J) (cover : ∀ i, i ∈ indices)
    (clauses : ClauseNetwork J) (a : Assignment) :
    nonemptyClauses indices clauses = true ↔ ClausesOK ∅ clauses a := by
  rw [clausesOK_empty_iff]
  simp only [nonemptyClauses,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.isEmpty_iff]
  exact ⟨fun checks j => checks j (cover j),fun checks j _ => checks j⟩

def mixedSeed {I J : Type} [Fintype I] [Fintype J] (net : PairNetwork I) (rows : ClauseNetwork J)
    (clauses : List J) : List (CutState ∅ net × ClauseCutState ∅ rows) :=
  if nonemptyClauses clauses rows then
    [(cutState ∅ net (fun _ => false),clausesState ∅ rows (fun _ => false))]
  else []

theorem mixedSeed_exact {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (indices : List I) (allPairs : ∀ i, i ∈ indices) (order : List Nat) (net : PairNetwork I)
    (pairNames : CoversNames order net) (rows : ClauseNetwork J) (clauses : List J)
    (allClauses : ∀ i, i ∈ clauses) :
    ReachableTable (productMachine (pairMachine indices allPairs order net pairNames)
      (clauseMachine clauses allClauses rows)) ∅ (mixedSeed net rows clauses) := by
  intro s
  constructor
  · intro used
    unfold mixedSeed at used
    split at used
    · rename_i check
      obtain rfl := List.mem_singleton.mp used
      exact ⟨fun _ => false,⟨historyOK_empty net _,
        (nonemptyClauses_exact clauses allClauses rows _).mp check⟩,rfl⟩
    · exact (List.not_mem_nil used).elim
  · rintro ⟨a,⟨_,good⟩,rfl⟩
    have check := (nonemptyClauses_exact clauses allClauses rows a).mpr good
    unfold mixedSeed
    rw [ite_eq_left check]
    apply List.mem_singleton.mpr
    change (cutState ∅ net a,clausesState ∅ rows a) =
      (cutState ∅ net (fun _ => false),clausesState ∅ rows (fun _ => false))
    apply Prod.ext
    · exact cutState_empty_eq net a (fun _ => false)
    · exact clausesState_empty_eq rows a (fun _ => false)

def solveMixed {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (indices : List I) (allPairs : ∀ i, i ∈ indices) (order : List Nat) (net : PairNetwork I)
    (pairNames : CoversNames order net) (rows : ClauseNetwork J) (clauses : List J)
    (allClauses : ∀ i, i ∈ clauses) : Bool :=
  let machine := productMachine (pairMachine indices allPairs order net pairNames)
    (clauseMachine clauses allClauses rows)
  !(runTable machine ∅ (mixedSeed net rows clauses) order).isEmpty

theorem solveMixed_exact {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (indices : List I) (allPairs : ∀ i, i ∈ indices) (order : List Nat) (net : PairNetwork I)
    (pairNames : CoversNames order net) (rows : ClauseNetwork J) (clauses : List J)
    (allClauses : ∀ i, i ∈ clauses) (unique : order.Nodup) (clauseNames : CoversClauseNames order rows) :
    solveMixed indices allPairs order net pairNames rows clauses allClauses = true ↔
      ∃ a : Assignment, NetworkAccepts net a ∧ ∀ j, (rows j).eval a = true := by
  have valid := productMachine_correct (pairMachine_correct indices allPairs order net pairNames)
    (clauseMachine_correct clauses allClauses rows)
  have seed := mixedSeed_exact indices allPairs order net pairNames rows clauses allClauses
  have exactRun := runTable_nonempty valid seed unique (fun _ _ h => by simp at h)
  refine exactRun.trans (exists_congr fun a => ?_)
  apply and_congr (historyOK_at_end _ net a ?_) (clausesOK_final _ rows a ?_)
  · intro i p used
    obtain ⟨first,second⟩ := pairNames i p used
    exact ⟨mem_finish.mpr (.inr first),mem_finish.mpr (.inr second)⟩
  · intro j l used
    exact mem_finish.mpr (.inr (clauseNames j l used))

theorem solveSeparated_exact {edges : NAE.Hypergraph} {pivots : Finset Nat}
    (sep : Separated edges pivots) [DecidableEq ↥pivots]
    (net : PairNetwork ↥pivots) (rep : ∀ x, CoversPivot edges x.val (net x))
    (indices : List ↥pivots) (allPairs : ∀ i, i ∈ indices) (order : List Nat) (unique : order.Nodup)
    (pairNames : CoversNames order net) {J : Type} [Fintype J] [DecidableEq J]
    (rows : ClauseNetwork J) (clauses : List J) (allClauses : ∀ i, i ∈ clauses)
    (clauseNames : CoversClauseNames order rows)
    (untouchedExact : ∀ a : Assignment, (∀ j, (rows j).eval a = true) ↔ NAE.Coloring (untouched edges pivots) a) :
    solveMixed indices allPairs order net pairNames rows clauses allClauses = true ↔
      ∃ a : Assignment, NAE.Coloring edges a := by
  rw [solveMixed_exact indices allPairs order net pairNames rows clauses allClauses unique clauseNames]
  constructor
  · rintro ⟨a,pairs,rowsOK⟩
    obtain ⟨b,_,solved⟩ := (full_factor_projection sep net rep a).mpr
      ⟨(untouchedExact a).mp rowsOK,pairs⟩
    exact ⟨b,solved⟩
  · rintro ⟨a,solved⟩
    obtain ⟨kept,pairs⟩ := (full_factor_projection sep net rep a).mp ⟨a,fun _ _ => rfl,solved⟩
    exact ⟨a,pairs,(untouchedExact a).mpr kept⟩

theorem untouched_cnf_exact (edges : NAE.Hypergraph) (pivots : Finset Nat) (a : Assignment) :
    (∀ j : Fin (NAE.encode (untouched edges pivots)).length,
      ((NAE.encode (untouched edges pivots))[j.val]).eval a = true) ↔
    NAE.Coloring (untouched edges pivots) a := by
  rw [← NAE.eval_encode,CNF.eval_eq_true_iff]
  constructor
  · intro ok c used
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
    exact ok ⟨i,hi⟩
  · exact fun ok i => ok _ (List.getElem_mem _)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.solveMixed_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.solveSeparated_exact
