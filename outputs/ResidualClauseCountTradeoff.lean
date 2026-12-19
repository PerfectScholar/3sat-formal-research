import ResidualWideClauseCount

/-! An eight-literal example attains the clause lower bound when only four auxiliaries are used. -/
namespace CanonicalResidual.WideAuxiliary.CriticalCore.Tradeoff

open Cslib.Logic.PL

def cycleRows : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],[(1,false),(2,true)],[(1,true),(2,false)],
   [(2,false),(3,true)],[(2,true),(3,false)],[(3,true),(0,true)],[(3,false),(0,false)]]

def auxiliary : Finset Nat := {0,1,2,3}

def boundary : Clause Nat := (List.range 8).map (fun i => (i+4,true))

def encoded : CNF Nat := cycleRows.zipIdx.map (fun p => (p.2+4,true) :: p.1)

private def witnesses : List (List Nat) := [[0],[1,2,3],[0,1],[2,3],[0,1,2],[3],[],[0,1,2,3]]

private def phase (k : Nat) (v : Nat) : Bool := (witnesses[k]?.getD []).contains v

private theorem table : ∀ k ∈ List.range 8, ∀ p ∈ cycleRows.zipIdx,
    Clause.eval (phase k) p.1 = (p.2 != k) := by decide

private theorem inner_only : ∀ r ∈ cycleRows, ∀ l ∈ r, l.1 ∈ auxiliary := by decide

private theorem indexed_bound : ∀ p ∈ cycleRows.zipIdx, p.2 < 8 := by decide

private theorem no_cycle (a : Nat → Bool) : cycleRows.eval a ≠ true := by
  intro h
  cases b0 : a 0 <;> cases b1 : a 1 <;> cases b2 : a 2 <;> cases b3 : a 3 <;>
    simp [cycleRows,CNF.eval_cons,Clause.eval_cons,Literal.eval,b0,b1,b2,b3] at h

theorem cycle_eight_exact : Represents encoded auxiliary boundary := by
  intro a
  constructor
  · rintro ⟨b,agree,model⟩
    by_contra missing
    apply no_cycle b
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp used
    have inZip : (r,i) ∈ cycleRows.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atIndex
    have seen : (i+4,true) :: r ∈ encoded := List.mem_map_of_mem (f := fun p => (p.2+4,true) :: p.1) inZip
    have no : a (i+4) ≠ true := fun h => missing ((Clause.eval_eq_true_iff ..).mpr
      ⟨(i+4,true),List.mem_map_of_mem (List.mem_range.mpr (indexed_bound _ inZip)),h⟩)
    have free : i+4 ∉ auxiliary := by simp [auxiliary]
    have off : b (i+4) ≠ true := fun h => no ((agree _ free).symm.trans h)
    have clause := (CNF.eval_eq_true_iff ..).mp model _ seen
    simpa [Clause.eval_cons,Literal.eval,off] using clause
  · intro yes
    obtain ⟨l,inside,holds⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨k,range,rfl⟩ := List.mem_map.mp inside
    let b (v : Nat) := if v ∈ auxiliary then phase k v else a v
    refine ⟨b,fun v off => by simp [b,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨item,present,rfl⟩ := List.mem_map.mp used
    by_cases same : item.2 = k
    · have free : item.2 + 4 ∉ auxiliary := by simp [auxiliary]
      have agreesHere : b (item.2+4) = a (item.2+4) := by simp [b,free]
      have outerOn : b (item.2+4) = true := by rw [agreesHere,same]; exact holds
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(item.2+4,true),List.mem_cons_self,outerOn⟩
    · have witness : Clause.eval (phase k) item.1 = true := by rw [table k range item present]; simp [same]
      obtain ⟨l,seen,holds⟩ := (Clause.eval_eq_true_iff ..).mp witness
      have inCycle := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp present)
      have inside := inner_only item.1 inCycle l seen
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_cons_of_mem _ seen,by simpa [b,inside] using holds⟩

theorem four_aux_eight_clauses_minimum {f : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ f, r.length ≤ 3) (exact : Represents f aux boundary) (few : aux.card ≤ 4) : 8 ≤ f.length := by
  by_contra smaller
  have short : f.length < boundary.length := by
    have len : boundary.length = 8 := rfl
    omega
  have needs := small_clause_count_forces_aux (a := fun _ => false) width exact (by decide) (by decide) short
  change 8 ≤ aux.card + 3 at needs
  omega

theorem four_aux_eight_attained : auxiliary.card = 4 ∧ encoded.length = 8 ∧
    (∀ r ∈ encoded, r.length ≤ 3) ∧ Represents encoded auxiliary boundary :=
  ⟨by decide,by decide,by decide,cycle_eight_exact⟩

end CanonicalResidual.WideAuxiliary.CriticalCore.Tradeoff

#print axioms CanonicalResidual.WideAuxiliary.CriticalCore.Tradeoff.four_aux_eight_clauses_minimum
#print axioms CanonicalResidual.WideAuxiliary.CriticalCore.Tradeoff.four_aux_eight_attained
