import ResidualScopeGuardMatchingQuotient
import ResidualScopeGuardAnchorSelectorPairBarrier

/-! Recognize a matching in the shared selector board and dispatch binary residuals. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient

open Cslib.Logic.PL Cslib.Complexity
open GuardAnchorSelector (Pair Table Prepared PairOnly triples triangleBad pairClause)

abbrev Query := Prepared × List (List Nat)

def ordered (p : Pair) : Pair := if p.1 ≤ p.2 then p else p.swap

def forbidden (t : Table) : List Pair := ((t.filter fun e => !e.2.isSome).map fun e => ordered e.1).dedup

def onlyPairs (s : Prepared) : Bool := (triples s.1).all fun q => !(triangleBad s.2 q)

def plan (q : Query) : Option Board :=
  let p := (forbidden q.1.2,q.2)
  if onlyPairs q.1 && valid p.1 then some p else none

def reduce (q : Query) : Option (CNF Nat) := (plan q).map compile

def finishBinary (f : CNF Nat) : Option Bool :=
  if f.all GuardFactor.short then some (TwoSAT.solve f) else none

def solve (q : Query) : Option Bool := (reduce q).bind finishBinary

def solveFormula (f : CNF Nat) : Option Bool :=
  solve (GuardAnchorSelector.fromFormula f,GuardAnchorSelector.obligations f)

theorem onlyPairs_exact (s : Prepared) : onlyPairs s = true ↔ PairOnly s := by
  simp [onlyPairs,PairOnly,List.all_eq_true]

private theorem same_clause (e : Pair × Option Bool) (a : Nat → Bool) :
    (deny (ordered e.1)).eval a = (pairClause e).eval a := by
  by_cases h : e.1.1 ≤ e.1.2
  · simp [deny,ordered,pairClause,h]
  · simp [deny,ordered,pairClause,h,Clause.eval_cons,Clause.eval_nil,Bool.or_comm]

theorem pair_board_eval {s : Prepared} (pairwise : PairOnly s) (a : Nat → Bool) :
    CNF.eval a ((forbidden s.2).map deny) = (GuardAnchorSelector.bans s).eval a := by
  have absent : (triples s.1).filter (triangleBad s.2) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t member
    obtain ⟨live,yes⟩ := List.mem_filter.mp member
    exact Bool.false_ne_true ((pairwise t live).symm.trans yes)
  apply Bool.eq_iff_iff.mpr
  simp only [GuardAnchorSelector.bans,absent,List.map_nil,List.append_nil,CNF.eval_map_eq_true_iff]
  constructor
  · intro check e he
    have used : ordered e.1 ∈ forbidden s.2 := List.mem_dedup.mpr (List.mem_map_of_mem he)
    exact (same_clause e a).symm ▸ check _ used
  · intro check p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hp)
    exact (same_clause e a).trans (check e he)

theorem plan_exact {q : Query} {p : Board} (made : plan q = some p) :
    Valid p.1 ∧ ∀ a, (source p).eval a = (GuardAnchorSelector.query (GuardAnchorSelector.bans q.1) q.2).eval a := by
  change (if (onlyPairs q.1 && valid (forbidden q.1.2)) then some (forbidden q.1.2,q.2) else none) = some p at made
  split at made
  · rename_i ok
    have checks := Bool.and_eq_true_iff.mp ok
    have eq := Option.some.inj made
    subst p
    refine ⟨(valid_exact _).mp checks.2,fun a => ?_⟩
    simp [source,GuardAnchorSelector.query,CNF.eval_append,pair_board_eval ((onlyPairs_exact _).mp checks.1) a]
  · contradiction

theorem reduce_exact {q : Query} {f : CNF Nat} (done : reduce q = some f) :
    f.Satisfiable ↔ (GuardAnchorSelector.query (GuardAnchorSelector.bans q.1) q.2).Satisfiable := by
  obtain ⟨p,ready,rfl⟩ := Option.map_eq_some_iff.mp done
  have validation := plan_exact ready
  exact (compile_sat validation.1).trans (exists_congr fun a => by rw [validation.2 a])

theorem finishBinary_exact {f : CNF Nat} {b : Bool} (done : finishBinary f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : f.all GuardFactor.short with
  | false => simp [finishBinary,h] at done
  | true =>
    have width : ∀ r ∈ f, r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp h _ hr)
    have bit : TwoSAT.solve f = b := by simpa [finishBinary,h] using done
    rw [← bit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]

theorem solve_exact {q : Query} {b : Bool} (done : solve q = some b) :
    b = true ↔ (GuardAnchorSelector.query (GuardAnchorSelector.bans q.1) q.2).Satisfiable := by
  obtain ⟨f,made,bit⟩ := Option.bind_eq_some_iff.mp done
  exact (finishBinary_exact bit).trans (reduce_exact made)

theorem solveFormula_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {b : Bool}
    (done : solveFormula f = some b) : b = true ↔ f ∈ GuardAnchorChoice.Language :=
  (solve_exact (q := (GuardAnchorSelector.fromFormula f,GuardAnchorSelector.obligations f)) done).trans
    (GuardAnchorSelector.language_exact width)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient
