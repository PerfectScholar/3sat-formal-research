import ResidualScopeGuardHiddenCore

/-! Realize the oracle by ordinary width-three clauses with the same unsigned supports. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardHidden

open Cslib.Logic.PL Cslib.Complexity

def indices (n : Nat) : List (Fin n × Bool) :=
  (List.finRange n).flatMap fun i => [(i,false),(i,true)]

def baseRows (n : Nat) : CNF Nat := [[(node 0,true)],[(node n,false)]]

def groupRows {n : Nat} (mode : Option (Word n)) (i : Fin n) (b : Bool) : CNF Nat :=
  [[(pairName i,b)],link (direction mode i b) i]

def activeRows {n : Nat} (mode : Option (Word n)) (s : Mask n) : CNF Nat :=
  baseRows n ++ (indices n).flatMap (fun p => if s p.1 p.2 then groupRows mode p.1 p.2 else [])

def guardRows {n : Nat} (mode : Option (Word n)) (p : Fin n × Bool) : CNF Nat :=
  (groupRows mode p.1 p.2).map ((keyName p.1 p.2,true) :: ·)

def encoded {n : Nat} (mode : Option (Word n)) : CNF Nat :=
  baseRows n ++ (indices n).flatMap (guardRows mode)

def scope (n : Nat) : List Nat := (indices n).map fun p => keyName p.1 p.2

def maskOf (n : Nat) (x : Nat → Bool) : Mask n := fun i b => !(x (keyName i b))

def compatibleProbe {n : Nat} (mode : Option (Word n)) (s : Mask n) : Bool := TwoSAT.solve (activeRows mode s)

def implicationProbe {n : Nat} (mode : Option (Word n)) (s t : Mask n) : Bool :=
  JointPivot.implies (activeRows mode s,activeRows mode t)

theorem index_mem {n : Nat} (p : Fin n × Bool) : p ∈ indices n := by
  obtain ⟨i,b⟩ := p
  exact List.mem_flatMap.mpr ⟨i,by simp,by cases b <;> simp⟩

theorem indices_length (n : Nat) : (indices n).length = 2*n := by
  have size (ls : List (Fin n)) : (ls.flatMap fun i => [(i,false),(i,true)]).length = 2*ls.length := by
    induction ls with
    | nil => rfl
    | cons i ls ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  simpa [indices] using size (List.finRange n)

theorem encoded_length {n : Nat} (mode : Option (Word n)) : (encoded mode).length = 4*n+2 := by
  have size (ls : List (Fin n × Bool)) : (ls.flatMap (guardRows mode)).length = 2*ls.length := by
    induction ls with
    | nil => rfl
    | cons i ls ih => simp [ih,guardRows,groupRows]; omega
  rw [encoded,List.length_append,size,indices_length]
  simp [baseRows]
  omega

theorem encoded_width {n : Nat} (mode : Option (Word n)) : WidthThree (encoded mode) := by
  intro r used
  rcases List.mem_append.mp used with base | rest
  · simp only [baseRows,List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl | rfl <;> simp
  · obtain ⟨p,_,made⟩ := List.mem_flatMap.mp rest
    simp only [guardRows,groupRows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at made
    rcases made with rfl | rfl <;> simp [link]

private theorem active_width {n : Nat} (mode : Option (Word n)) (s : Mask n) :
    ∀ r ∈ activeRows mode s, r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with base | rest
  · simp only [baseRows,List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl | rfl <;> simp
  · obtain ⟨⟨i,b⟩,_,made⟩ := List.mem_flatMap.mp rest
    by_cases yes : s i b = true
    · simp only [yes,ite_true,groupRows,List.mem_cons,List.not_mem_nil,or_false] at made
      rcases made with rfl | rfl <;> simp [link]
    · simp [yes] at made

private theorem reps (a : Nat → Bool) {n : Nat} (mode : Option (Word n)) (i : Fin n) (b : Bool) :
    (groupRows mode i b).eval a = true ↔
      a (pairName i) = b ∧ (link (direction mode i b) i.val).eval a = true := by
  simp [groupRows,CNF.eval_cons,Clause.eval_cons,Literal.eval]

private theorem base_eval (n : Nat) (a : Nat → Bool) :
    (baseRows n).eval a = true ↔ a (node 0) = true ∧ a (node n) = false := by
  simp [baseRows,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem active_eval {n : Nat} (mode : Option (Word n)) (s : Mask n) (a : Nat → Bool) :
    (activeRows mode s).eval a = true ↔ Holds mode s a := by
  unfold activeRows
  rw [CNF.eval_append,Bool.and_eq_true,base_eval,CNF.eval_flatMap_eq_true_iff]
  apply and_congr_right
  intro _
  constructor
  · intro every i b hit
    have yes := every (i,b) (index_mem (i,b))
    exact (reps a mode i b).mp (by simpa [hit] using yes)
  · intro every p _
    obtain ⟨i,b⟩ := p
    by_cases hit : s i b = true
    · simpa only [hit,ite_true] using (reps a mode i b).mpr (every i b hit)
    · simp [hit]

theorem compatible_exact {n : Nat} (positive : 0 < n) (mode : Option (Word n)) (s : Mask n) :
    compatibleProbe mode s = true ↔ Feasible mode s := by
  have sat : compatibleProbe mode s = true ↔ (activeRows mode s).Satisfiable :=
    (TwoSAT.solve_eq_true_iff_mem _).trans (and_iff_right (active_width mode s))
  exact sat.trans ((exists_congr (active_eval mode s)).trans (feasible_exact positive mode s).symm)

theorem implication_exact {n : Nat} (positive : 0 < n) (mode : Option (Word n)) (s t : Mask n) :
    implicationProbe mode s t = true ↔ ¬ Feasible mode s ∨ Included t s := by
  rw [implicationProbe,JointPivot.implies_spec _ _ (active_width mode s)]
  simp only [active_eval,entailment_exact positive]

private theorem scope_even {n v : Nat} (used : v ∈ scope n) : v % 2 = 0 := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := List.mem_map.mp used
  cases b <;> simp [keyName] <;> omega

private theorem pair_out (n i : Nat) : pairName i ∉ scope n := by
  intro seen
  have even := scope_even seen
  unfold pairName at even
  omega

private theorem node_out (n i : Nat) : node i ∉ scope n := by
  intro seen
  have even := scope_even seen
  unfold node at even
  omega

private theorem mixed_eval {n : Nat} (mode : Option (Word n)) (p : Fin n × Bool) (x a : Nat → Bool) :
    (guardRows mode p).eval (blend (scope n) x a) = true ↔
      x (keyName p.1 p.2) = true ∨ (groupRows mode p.1 p.2).eval a = true := by
  have key : keyName p.1 p.2 ∈ scope n := List.mem_map_of_mem (index_mem p)
  simp only [guardRows,groupRows,List.map_cons,List.map_nil,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    link,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,blend,List.contains_iff_mem,key,
    pair_out,node_out,ite_true,ite_false,beq_iff_eq,Bool.and_eq_true,Bool.or_eq_true]
  tauto

theorem projected_eval {n : Nat} (mode : Option (Word n)) (x a : Nat → Bool) :
    (encoded mode).eval (blend (scope n) x a) = true ↔ Holds mode (maskOf n x) a := by
  unfold encoded
  rw [CNF.eval_append,Bool.and_eq_true,base_eval,CNF.eval_flatMap_eq_true_iff]
  have base : (blend (scope n) x a (node 0) = true ∧ blend (scope n) x a (node n) = false) ↔
      (a (node 0) = true ∧ a (node n) = false) := by simp [blend,node_out]
  rw [base]
  apply and_congr_right
  intro _
  constructor
  · intro every i b hit
    have cov := (mixed_eval mode (i,b) x a).mp (every (i,b) (index_mem (i,b)))
    have no : x (keyName i b) ≠ true := by simpa [maskOf,Bool.not_eq_true'] using hit
    exact (reps a mode i b).mp (cov.resolve_left no)
  · intro every p _
    apply (mixed_eval mode p x a).mpr
    by_cases h : x (keyName p.1 p.2) = true
    · exact Or.inl h
    · exact Or.inr ((reps a mode p.1 p.2).mpr (every p.1 p.2 (by simpa [maskOf] using h)))

theorem projected_exact {n : Nat} (positive : 0 < n) (mode : Option (Word n)) (x : Nat → Bool) :
    (∃ a, (encoded mode).eval (blend (scope n) x a) = true) ↔ Feasible mode (maskOf n x) :=
  (exists_congr (projected_eval mode x)).trans (feasible_exact positive mode _).symm

def visiblePairs (n : Nat) : CNF Nat :=
  (List.finRange n).map fun (i : Fin n) => [(keyName i false,true),(keyName i true,true)]

def visibleChain {n : Nat} (w : Word n) : Clause Nat :=
  (List.finRange n).map fun (i : Fin n) => (keyName i (w i),true)

def visibleSummary {n : Nat} (mode : Option (Word n)) : CNF Nat :=
  visiblePairs n ++ mode.elim [] (fun w => [visibleChain w])

theorem visibleSummary_exact {n : Nat} (positive : 0 < n) (mode : Option (Word n)) (x : Nat → Bool) :
    (visibleSummary mode).eval x = true ↔
      ∃ a, (encoded mode).eval (blend (scope n) x a) = true := by
  rw [projected_exact positive mode x,visibleSummary,CNF.eval_append,Bool.and_eq_true]
  have pairs : (visiblePairs n).eval x = true ↔ PairFree (maskOf n x) := by
    rw [visiblePairs,CNF.eval_map_eq_true_iff]
    have pair (i : Fin n) :
        Clause.eval x [(keyName i false,true),(keyName i true,true)] = true ↔
          ¬ (maskOf n x i false = true ∧ maskOf n x i true = true) := by
      cases p : x (keyName i false) <;> cases q : x (keyName i true) <;>
        simp [maskOf,Clause.eval_cons,Literal.eval,p,q]
    simp only [PairFree,pair,List.mem_finRange,true_implies]
  rw [pairs]
  unfold Feasible
  apply and_congr_right
  intro _
  cases mode with
  | none => simp
  | some w =>
    classical
    have clause : (visibleChain w).eval x = true ↔ ¬ FullPick w (maskOf n x) := by
      rw [Clause.eval_eq_true_iff]
      constructor
      · rintro ⟨l,used,yes⟩ full
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
        have fail := full i
        change x (keyName i (w i)) = true at yes
        simp [maskOf,yes] at fail
      · intro missing
        by_contra! none
        apply missing
        intro i
        have absent : x (keyName i (w i)) ≠ true := fun yes =>
          none (keyName i (w i),true) (List.mem_map_of_mem (by simp)) yes
        simpa [maskOf] using absent
    simpa [CNF.eval_cons] using clause

theorem visibleSummary_size {n : Nat} (mode : Option (Word n)) :
    (visibleSummary mode).length ≤ n+1 := by
  cases mode <;> simp [visibleSummary,visiblePairs]

theorem same_unsigned {n : Nat} (w : Word n) :
    (encoded (some w)).map (List.map Prod.fst) = (encoded (none : Option (Word n))).map (List.map Prod.fst) := by
  simp only [encoded,List.map_append]
  congr 1
  simp only [List.flatMap_def,List.map_flatten,List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p _
  simp [guardRows,groupRows,link]

end CanonicalResidual.PinSummary.ExteriorScope.GuardHidden
