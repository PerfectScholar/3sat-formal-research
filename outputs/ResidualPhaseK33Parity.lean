import ResidualPhaseProductParityInvariant

namespace CanonicalResidual.ProjectionWidth.K33Parity

open Cslib.Logic.PL
open ProductParityInvariant (Equation bit tally delta addEquation Good ClosedPairs support)
open scoped BigOperators

abbrev Vertex := Nat × Nat × Nat × Bool

def vertices : List Vertex :=
  [(0,1,2,true),(3,4,5,false),(6,7,8,false),(0,3,6,false),(1,4,7,false),(2,5,8,false)]

def equation (v : Vertex) : Equation := ({v.1,v.2.1,v.2.2.1},bit v.2.2.2)

def vertexEquations : List Equation := vertices.map equation

def pairEquations : List Equation :=
  vertexEquations.flatMap (fun p => vertexEquations.map (addEquation p))

def constraints : List Equation :=
  ((∅,0) :: vertexEquations ++ pairEquations.filter (fun q => decide (q.1.card ≤ 4))).dedup

theorem constraints_closed : ClosedPairs constraints := by
  have check : constraints.all (fun p => constraints.all (fun q =>
      (decide (5 < (p.1 ∪ q.1).card)) || decide (addEquation p q ∈ constraints))) = true := by
    decide +kernel
  intro p hp q hq small
  have yes := List.all_eq_true.mp (List.all_eq_true.mp check p hp) q hq
  simpa [Nat.not_lt_of_ge small] using yes

theorem empty_good (a : Nat → Bool) : Good constraints ∅ a := by
  intro q used included
  have audit : constraints.all (fun p => decide (p.1 ≠ ∅) || decide (p.2 = 0)) = true := by
    decide +kernel
  have empty : q.1 = ∅ := le_antisymm included (by simp)
  have result := List.all_eq_true.mp audit q used
  have zero : q.2 = 0 := by simpa [empty] using result
  simp [empty,tally,zero]

def literalRow (v : Vertex) (x y z : Bool) : Clause Nat :=
  [(v.1,!x),(v.2.1,!y),(v.2.2.1,!z)]

def rows (v : Vertex) : CNF Nat :=
  if v.2.2.2 then
    [literalRow v false false false, literalRow v false true true,
     literalRow v true false true, literalRow v true true false]
  else
    [literalRow v false false true, literalRow v false true false,
     literalRow v true false false, literalRow v true true true]

def cnf : CNF Nat := vertices.flatMap rows

theorem rows_eval (v : Vertex) (a : Nat → Bool) :
    (rows v).eval a = true ↔
      bit (a v.1) + bit (a v.2.1) + bit (a v.2.2.1) = bit v.2.2.2 := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  cases hp : v.2.2.2 <;> cases hx : a v.1 <;> cases hy : a v.2.1 <;> cases hz : a v.2.2.1 <;>
    simp [rows,literalRow,bit,hp,hx,hy,hz,two,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem rows_support {v : Vertex} {r : Clause Nat} (used : r ∈ rows v) :
    support r = (equation v).1 := by
  have literal (a b c : Bool) : support (literalRow v a b c) = (equation v).1 := by
    simp [literalRow,support,equation,List.toFinset_cons]
  unfold rows at used
  split at used <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used <;>
    rcases used with rfl | rfl | rfl | rfl <;> apply literal

theorem width_three : ∀ r ∈ cnf, r.length = 3 := by
  intro r used
  have check : cnf.all (fun r => r.length == 3) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp check r used)

theorem tally_vertex {v : Vertex} (used : v ∈ vertices) (a : Nat → Bool) :
    tally (equation v).1 a = bit (a v.1) + bit (a v.2.1) + bit (a v.2.2.1) := by
  have check : vertices.all (fun p => decide (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.1)) = true := by
    decide +kernel
  obtain ⟨first,last,apart⟩ := of_decide_eq_true (List.all_eq_true.mp check v used)
  simp [tally,equation,Finset.sum_insert,first,last,apart,add_assoc]

theorem equation_certified {v : Vertex} (used : v ∈ vertices) : equation v ∈ constraints := by
  apply List.mem_dedup.mpr
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem used))

theorem source_valid {r : Clause Nat} (used : r ∈ cnf) :
    ProductParityInvariant.ValidClause constraints r := by
  intro a has
  obtain ⟨v,hv,localRow⟩ := List.mem_flatMap.mp used
  have equal := has (equation v) (equation_certified hv) (rows_support localRow).ge
  rw [tally_vertex hv] at equal
  exact (CNF.eval_eq_true_iff ..).mp ((rows_eval v a).mpr equal) r localRow

theorem unsatisfiable : ¬ cnf.Satisfiable := by
  rintro ⟨a,model⟩
  let x (n : Nat) := bit (a n)
  have sat (v : Vertex) (h : v ∈ vertices) :=
    (rows_eval v a).mp ((CNF.eval_flatMap_eq_true_iff ..).mp model v h)
  have r₀ : x 0 + x 1 + x 2 = 1 := sat (0,1,2,true) (by decide +kernel)
  have r₁ : x 3 + x 4 + x 5 = 0 := sat (3,4,5,false) (by decide +kernel)
  have r₂ : x 6 + x 7 + x 8 = 0 := sat (6,7,8,false) (by decide +kernel)
  have c₀ : x 0 + x 3 + x 6 = 0 := sat (0,3,6,false) (by decide +kernel)
  have c₁ : x 1 + x 4 + x 7 = 0 := sat (1,4,7,false) (by decide +kernel)
  have c₂ : x 2 + x 5 + x 8 = 0 := sat (2,5,8,false) (by decide +kernel)
  have impossible : (1 : ZMod 2) = 0 := calc
    1 = (x 0 + x 1 + x 2) + (x 3 + x 4 + x 5) + (x 6 + x 7 + x 8) := by simp [r₀,r₁,r₂]
    _ = (x 0 + x 3 + x 6) + (x 1 + x 4 + x 7) + (x 2 + x 5 + x 8) := by ac_rfl
    _ = 0 := by simp [c₀,c₁,c₂]
  exact one_ne_zero impossible

end CanonicalResidual.ProjectionWidth.K33Parity

#print axioms CanonicalResidual.ProjectionWidth.K33Parity.constraints_closed
#print axioms CanonicalResidual.ProjectionWidth.K33Parity.source_valid
#print axioms CanonicalResidual.ProjectionWidth.K33Parity.unsatisfiable
