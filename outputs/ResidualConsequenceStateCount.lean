import ResidualConsequenceClosure

/-! A polynomial bound on a closure does not bound the size of a prescribed branch tree. -/
namespace CanonicalResidual.ConsequenceClosure

open Cslib.Logic.PL

theorem closed_branch_eval (f : CNF Nat) (path : List (Literal Nat)) (a : Nat → Bool) :
    ((closedFormula f).restrictList path).eval a = (f.restrictList path).eval a := by
  rw [CNF.eval_restrictList, CNF.eval_restrictList, closedFormula_eval]

def branchRow (i : Nat) : Clause Nat := [(3*i,true),(3*i+1,true),(3*i+2,true)]

def terminalRow (i : Nat) : Clause Nat := [(3*i+1,true),(3*i+2,true)]

private def baseRows (is : List (Fin n)) : CNF Nat := is.map fun i => branchRow i.val

private def branchPath (b : Fin n → Bool) (is : List (Fin n)) : List (Literal Nat) :=
  is.map fun i => (3*i.val,b i)

private def chosenRows (b : Fin n → Bool) (is : List (Fin n)) : CNF Nat :=
  (is.filter (fun i => !b i)).map fun i => terminalRow i.val

private theorem restrict_singleton_pivot (i : Nat) (b : Bool) :
    CNF.restrict [branchRow i] (3*i) b = if b then [] else [terminalRow i] := by
  cases b <;> simp [CNF.restrict, branchRow, terminalRow]

private theorem restrict_terminal (i j : Nat) (b : Bool) :
    CNF.restrict [terminalRow i] (3*j) b = [terminalRow i] := by
  have a : 3*j ≠ 3*i+1 := by omega
  have c : 3*j ≠ 3*i+2 := by omega
  simp [CNF.restrict, terminalRow, a, c, Ne.symm a, Ne.symm c]

private theorem restrict_other_row {i j : Nat} (different : i ≠ j) (b : Bool) :
    CNF.restrict [branchRow i] (3*j) b = [branchRow i] := by
  have x : 3*j ≠ 3*i := by omega
  have a : 3*j ≠ 3*i+1 := by omega
  have c : 3*j ≠ 3*i+2 := by omega
  simp [CNF.restrict, branchRow, x, a, c, Ne.symm x, Ne.symm a, Ne.symm c]

private theorem restrict_append' (f g : CNF Nat) (v : Nat) (b : Bool) :
    (f++g).restrict v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict, List.filter_append, List.map_append]

private theorem restrictList_append' (f g : CNF Nat) (ps : List (Literal Nat)) :
    (f++g).restrictList ps = f.restrictList ps ++ g.restrictList ps := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih => simp only [CNF.restrictList_cons, restrict_append', ih]

private theorem untouched {is : List (Fin n)} {i : Fin n} (missing : i ∉ is) (b : Bool) :
    (baseRows is).restrict (3*i.val) b = baseRows is := by
  induction is with
  | nil => rfl
  | cons j rest ih =>
    have ne : j.val ≠ i.val := fun h => missing (List.mem_cons.mpr (.inl (Fin.ext h.symm)))
    have tail : i ∉ rest := fun h => missing (List.mem_cons_of_mem _ h)
    change CNF.restrict ([branchRow j.val] ++ baseRows rest) _ _ = _
    rw [restrict_append', restrict_other_row ne, ih tail]
    rfl

private theorem terminal_after {n : Nat} (i : Nat) (b : Fin n → Bool) (is : List (Fin n)) :
    CNF.restrictList [terminalRow i] (branchPath b is) = [terminalRow i] := by
  induction is with
  | nil => rfl
  | cons j rest ih =>
    change (CNF.restrict [terminalRow i] (3*j.val) (b j)).restrictList (branchPath b rest) = _
    rw [restrict_terminal, ih]

private theorem empty_restrictList (ps : List (Literal Nat)) :
    CNF.restrictList ([] : CNF Nat) ps = [] := by
  induction ps with
  | nil => rfl
  | cons p rest ih => exact ih

private theorem residual_equation (b : Fin n → Bool) (is : List (Fin n)) (nodup : is.Nodup) :
    (baseRows is).restrictList (branchPath b is) = chosenRows b is := by
  induction is with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨miss, tail⟩ := List.nodup_cons.mp nodup
    change (CNF.restrict ([branchRow i.val] ++ baseRows rest) (3*i.val) (b i)).restrictList
      (branchPath b rest) = _
    rw [restrict_append', restrict_singleton_pivot, untouched miss, restrictList_append', ih tail]
    cases bit : b i
    · simp [bit, terminal_after, chosenRows]
    · simp [bit, empty_restrictList, chosenRows]

def branchInput (n : Nat) : CNF Nat := baseRows (List.finRange n)

def residual (n : Nat) (b : Fin n → Bool) : CNF Nat :=
  (branchInput n).restrictList (branchPath b (List.finRange n))

private def testAssignment (i : Nat) (v : Nat) : Bool :=
  decide (v ≠ 3*i+1 ∧ v ≠ 3*i+2)

private theorem test_self (i : Nat) : (terminalRow i).eval (testAssignment i) = false := by
  simp [terminalRow, testAssignment, Clause.eval_cons, Literal.eval]

private theorem test_other {i j : Nat} (different : i ≠ j) :
    (terminalRow j).eval (testAssignment i) = true := by
  have a : 3*j+1 ≠ 3*i+1 := by omega
  have b : 3*j+1 ≠ 3*i+2 := by omega
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(3*j+1,true),List.mem_cons_self,decide_eq_true ⟨a,b⟩⟩

theorem residual_eval (n : Nat) (b : Fin n → Bool) (i : Fin n) :
    (residual n b).eval (testAssignment i.val) = b i := by
  unfold residual branchInput
  rw [residual_equation b _ (List.nodup_finRange _)]
  cases bit : b i
  · apply Bool.eq_false_iff.mpr
    intro model
    have found : terminalRow i.val ∈ chosenRows b (List.finRange n) := by
      apply List.mem_map.mpr
      exact ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i, by simp [bit]⟩,rfl⟩
    have yes := (CNF.eval_eq_true_iff ..).mp model _ found
    rw [test_self] at yes
    contradiction
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨j,used,rfl⟩ := List.mem_map.mp hr
    have neq : i.val ≠ j.val := by
      intro same
      have jEq : i = j := Fin.ext same
      have on := (List.mem_filter.mp used).2
      simp [← jEq, bit] at on
    exact test_other neq

/-- The closure preserves even semantic distinctions at every leaf of this prescribed split. -/
theorem closed_residuals_injective (n : Nat) :
    Function.Injective (fun (b : Fin n → Bool) (a : Nat → Bool) =>
      (closedFormula (residual n b)).eval a) := by
  intro b c same
  funext i
  have atTest := congrFun same (testAssignment i.val)
  simpa only [closedFormula_eval, residual_eval] using atTest

noncomputable def residualEvaluations (n : Nat) : Finset ((Nat → Bool) → Bool) := by
  classical
  exact Finset.univ.image (fun (b : Fin n → Bool) (a : Nat → Bool) =>
    (closedFormula (residual n b)).eval a)

theorem closed_residual_count (n : Nat) : (residualEvaluations n).card = 2^n := by
  classical
  unfold residualEvaluations
  rw [Finset.card_image_of_injective _ (closed_residuals_injective n), Finset.card_univ, Fintype.card_fun]
  simp

end CanonicalResidual.ConsequenceClosure

#print axioms CanonicalResidual.ConsequenceClosure.closed_residuals_injective
#print axioms CanonicalResidual.ConsequenceClosure.closed_residual_count
#print axioms CanonicalResidual.ConsequenceClosure.closed_branch_eval
