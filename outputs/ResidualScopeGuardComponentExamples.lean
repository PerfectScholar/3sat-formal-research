import ResidualScopeGuardComponentNative

/-! Two guard groups can interact even when neither group alone forces a row. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardComponents.Examples

open Cslib.Logic.PL

def pairFormula : CNF Nat := [[(0,true),(2,true),(3,true)],[(1,true),(2,false),(3,true)],
  [(1,true),(2,true),(3,false)],[(1,true),(2,false),(3,false)]]

def pairQuery : Query := (pairFormula,[0,1])

def pinnedPair : Query := (pairFormula ++ [[(0,false)],[(1,false)]],[0,1])

theorem separate_guards_satisfiable :
    GuardGroups.forced pairQuery [(0,true)] = false ∧ GuardGroups.forced pairQuery [(1,true)] = false := by
  decide +kernel

theorem pair_learned : compiled pairQuery = [[(0,true),(1,true)]] ∨
    compiled pairQuery = [[(1,true),(0,true)]] := by decide +kernel

theorem pair_sat : GuardGroups.trySAT pairFormula = none ∧ run pairQuery = some true := by decide +kernel

theorem pinned_pair_unsat : GuardGroups.trySAT pinnedPair.1 = none ∧ run pinnedPair = some false := by decide +kernel

def tripleFormula : CNF Nat := [[(0,true),(3,true)],[(1,true),(3,false),(4,true)],[(2,true),(4,false)]]

def tripleQuery : Query := (tripleFormula,[0,1,2])

theorem triple_outside_guard : ready tripleQuery = false := by decide +kernel

theorem triple_pairs_survive :
    ([[],[[(0,true)]],[[(1,true)]],[[(2,true)]],
      [[(0,true)],[(1,true)]],[[(0,true)],[(2,true)]],[[(1,true)],[(2,true)]]] : List (CNF Nat)).all
        (fun ks => Cslib.Complexity.TwoSAT.solve (guards (splitRows tripleQuery) ks)) = true := by
  decide +kernel

private theorem eval_three (x a : Nat → Bool) :
    tripleFormula.eval (blend [0,1,2] x a) =
      ((x 0 || a 3) && ((x 1 || (!a 3 || a 4)) && (x 2 || !a 4))) := by
  simp [tripleFormula,CNF.eval_cons,Clause.eval_cons,Literal.eval,blend]

theorem triple_projection (x : Nat → Bool) :
    (∃ a, tripleFormula.eval (blend [0,1,2] x a) = true) ↔ (x 0 || x 1 || x 2) = true := by
  constructor
  · rintro ⟨a,yes⟩
    rw [eval_three] at yes
    cases xb : x 0 <;> cases yb : x 1 <;> cases zb : x 2 <;>
      cases ub : a 3 <;> cases vb : a 4 <;> simp [xb,yb,zb,ub,vb] at yes ⊢
  · intro yes
    let a (v : Nat) := if v = 3 then !x 0 else !(x 0 || x 1)
    refine ⟨a,?_⟩
    rw [eval_three]
    cases xb : x 0 <;> cases yb : x 1 <;> cases zb : x 2 <;>
      simp [a,xb,yb,zb] at yes ⊢

theorem triple_no_binary_projection : ¬ ∃ g : CNF Nat,
    (∀ r ∈ g, (r : Clause Nat).length ≤ 2) ∧
      (∀ x : Nat → Bool, g.eval x = true ↔ ∃ a, tripleFormula.eval (blend [0,1,2] x a) = true) := by
  classical
  rintro ⟨g,width,represents⟩
  let zero : Nat → Bool := fun _ => false
  have no : g.eval zero = false := Bool.eq_false_of_not_eq_true (fun yes => by
    have impossible := (triple_projection zero).mp ((represents zero).mp yes)
    simp [zero] at impossible)
  obtain ⟨c,used,blocked⟩ := false_clause no
  let names := c.map Prod.fst
  have size : names.toFinset.card ≤ 2 := (List.toFinset_card_le _).trans (by simpa [names] using width c used)
  have missing : ∃ i : Fin 3, i.val ∉ names := by
    by_contra! all
    let place (i : Fin 3) : names.toFinset := ⟨i.val,List.mem_toFinset.mpr (all i)⟩
    have inj : Function.Injective place := fun i j eq => Fin.ext (congrArg Subtype.val eq)
    have count := Fintype.card_le_of_injective place inj
    simp only [Fintype.card_fin,Fintype.card_coe] at count
    omega
  obtain ⟨i,absent⟩ := missing
  let x (v : Nat) := decide (v = i.val)
  have hx : (x 0 || x 1 || x 2) = true := by
    have loc : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases loc with h | h | h <;> simp [x,h]
  have sat := (represents x).mpr ((triple_projection x).mpr hx)
  have stays : c.eval x = c.eval zero := by
    apply Clause.eval_congr
    intro l live
    have off : l.1 ≠ i.val := fun eq => absent (eq ▸ List.mem_map_of_mem live)
    simp [x,zero,off]
  have yes := (CNF.eval_eq_true_iff ..).mp sat c used
  rw [stays,blocked] at yes
  contradiction

end CanonicalResidual.PinSummary.ExteriorScope.GuardComponents.Examples
