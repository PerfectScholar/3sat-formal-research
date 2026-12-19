import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCuts
import ResidualSemanticSupportTseitin

/-! Binary semantic derivations for propagation and guarded proof lifting. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

open Cslib.Logic.PL Finset
open SemanticSupport

abbrev RowBound {V : Type} (f : CNF V) (w : Nat) := ∀ r ∈ f, (r : Clause V).length ≤ w

abbrev RowsFrom {V : Type} [DecidableEq V] (input : Fact V → Prop) (w : Nat) (f : CNF V) :=
  ∀ r ∈ f, Derivation input 2 w (clauseFact r)

variable {V : Type} [DecidableEq V] {input out : Fact V → Prop} {w u : Nat}

theorem row_input {f : CNF V} (width : RowBound f w) : RowsFrom (ClauseInputs f) w f :=
  fun r hr => .input ⟨r,hr,rfl⟩ ((clause_width r).trans (width r hr))

omit [DecidableEq V] in
theorem transfer {p : Fact V} (small : w ≤ u)
    (proof : Derivation input 2 w p)
    (roots : ∀ q, input q → q.scope.card ≤ w → Derivation out 2 u q) :
    Derivation out 2 u p := by
  induction proof with
  | input source fits => exact roots _ source fits
  | infer premises fan fits _ valid ih =>
    exact .infer premises fan (fits.trans small) ih valid

theorem transfer_rows {f : CNF V} {p : Fact V} (small : w ≤ u)
    (proof : Derivation (ClauseInputs f) 2 w p) (roots : RowsFrom out u f) :
    Derivation out 2 u p := by
  apply transfer small proof
  rintro q ⟨r,hr,rfl⟩ _
  exact roots r hr

omit [DecidableEq V] in
theorem infer_one {p q : Fact V} (fits : q.scope.card ≤ w)
    (proof : Derivation input 2 w p) (valid : ∀ a, p.holds a → q.holds a) :
    Derivation input 2 w q :=
  .infer [p] (by simp) fits (by simpa using proof) fun a good => valid a (good p (by simp))

omit [DecidableEq V] in
theorem infer_two {p q r : Fact V} (fits : r.scope.card ≤ w)
    (left : Derivation input 2 w p) (right : Derivation input 2 w q)
    (valid : ∀ a, p.holds a → q.holds a → r.holds a) : Derivation input 2 w r := by
  refine .infer [p,q] (by simp) fits ?_ (fun a all => valid a (all p (by simp)) (all q (by simp)))
  intro t used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact left
  · exact right

theorem empty_width : (clauseFact ([] : Clause V)).scope.card ≤ w := by
  simp [clauseFact,clauseScope]

theorem restrict_bound {f : CNF V} (width : RowBound f w) (v : V) (bit : Bool) :
    RowBound (f.restrict v bit) w := by
  intro r used
  obtain ⟨c,hc,_,_,len⟩ := CNF.exists_clause_subset_of_mem_restrict used
  exact len.trans (width c hc)

theorem restrict_source {f : CNF V} {r : Clause V} {v : V} {bit : Bool}
    (used : r ∈ f.restrict v bit) :
    ∃ c ∈ f, r.length ≤ c.length ∧ ∀ a : V → Bool,
      a v = bit → c.eval a = true → r.eval a = true := by
  obtain ⟨c,hc,neg,rfl⟩ := CNF.mem_restrict.mp used
  refine ⟨c,hc,List.length_filter_le _ _,fun a phase model => ?_⟩
  rw [Clause.eval_filter_ne_neg a neg, ← phase, Function.update_eq_self]
  exact model

theorem unit_restrict_rows {f : CNF V} {l : Literal V}
    (bound : RowBound f w) (rows : RowsFrom input w f) (unit : [l] ∈ f) :
    RowsFrom input w (f.restrict l.1 l.2) := by
  intro r used
  obtain ⟨c,hc,len,valid⟩ := restrict_source used
  apply infer_two ((clause_width r).trans (len.trans (bound c hc))) (rows c hc) (rows _ unit)
  intro a hc hu
  exact valid a (by simpa [clauseFact,Clause.eval_cons,Literal.eval] using hu) hc

private theorem propagate_aux (n : Nat) (f : CNF V)
    (bound : RowBound f w) (rows : RowsFrom input w f) :
    RowBound (CNF.unitPropagateWithTrailAux n f).2 w ∧
      RowsFrom input w (CNF.unitPropagateWithTrailAux n f).2 := by
  induction n generalizing f with
  | zero => exact ⟨bound,rows⟩
  | succ n ih =>
    cases h : f.findUnit? with
    | none => simpa [CNF.unitPropagateWithTrailAux,h] using And.intro bound rows
    | some l =>
      simpa [CNF.unitPropagateWithTrailAux,h] using
        ih (f.restrict l.1 l.2) (restrict_bound bound l.1 l.2)
          (unit_restrict_rows bound rows (CNF.mem_of_findUnit?_eq_some h))

theorem propagate_rows {f : CNF V} (bound : RowBound f w) (rows : RowsFrom input w f) :
    RowBound f.unitPropagate w ∧ RowsFrom input w f.unitPropagate :=
  propagate_aux f.length f bound rows

def guard (v : V) (bit : Bool) (p : Fact V) : Fact V where
  scope := insert v p.scope
  holds a := a v = bit → p.holds a
  equalOn same := by
    have atPivot := same v (mem_insert_self _ _)
    have inside := p.equalOn (fun x hx => same x (mem_insert_of_mem hx))
    simp only [atPivot,inside]

theorem guard_width (v : V) (bit : Bool) (p : Fact V) :
    (guard v bit p).scope.card ≤ p.scope.card + 1 := Finset.card_insert_le _ _

theorem guard_proof (v : V) (bit : Bool) {p : Fact V} (proof : Derivation input 2 w p)
    (roots : ∀ q, input q → q.scope.card ≤ w → Derivation out 2 (w+1) (guard v bit q)) :
    Derivation out 2 (w+1) (guard v bit p) := by
  induction proof with
  | input source fits => exact roots _ source fits
  | infer premises fan fits _ valid ih =>
    refine .infer (premises.map (guard v bit)) (by simpa using fan)
      ((guard_width _ _ _).trans (Nat.succ_le_succ fits)) ?_ ?_
    · intro q used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      exact ih r hr
    · intro a all phase
      exact valid a fun q hq => all (guard v bit q) (List.mem_map_of_mem hq) phase

theorem guard_restrict {f : CNF V} {p : Fact V} (bound : RowBound f w) (v : V) (bit : Bool)
    (proof : Derivation (ClauseInputs (f.restrict v bit)) 2 w p) :
    Derivation (ClauseInputs f) 2 (w+1) (guard v bit p) := by
  apply guard_proof v bit proof
  rintro q ⟨r,hr,rfl⟩ fits
  obtain ⟨c,hc,_,valid⟩ := restrict_source hr
  apply infer_one ((guard_width _ _ _).trans (Nat.succ_le_succ fits))
  · exact row_input (fun s hs => (bound s hs).trans (Nat.le_succ _)) c hc
  · exact fun a hc phase => valid a phase hc

theorem combine_phases {v : V}
    (lo : Derivation input 2 w (guard v false (clauseFact [])))
    (hi : Derivation input 2 w (guard v true (clauseFact []))) :
    Derivation input 2 w (clauseFact []) := by
  apply infer_two empty_width lo hi
  intro a l r
  cases h : a v
  · exact l h
  · exact r h

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width
