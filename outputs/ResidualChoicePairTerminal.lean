import ResidualChoicePairMerge

/-! Cache the feasible signed literals of the binary frame, then erase its
entailed rows and narrow the remaining rows simultaneously. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback

open Cslib.Logic.PL Cslib.Complexity
open SingleBlocker (Lit)

def feasible (base : CNF Nat) (l : Lit) : Bool := TwoSAT.solve (base ++ [[l]])

private theorem feasible_exact {base : CNF Nat} (small : ∀ r ∈ base, r.length ≤ 2) (l : Lit) :
    feasible base l = true ↔ ∃ a, base.eval a = true ∧ l.eval a = true := by
  have width : ∀ r ∈ base ++ [[l]], r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with h | h
    · exact small r h
    · obtain rfl := List.mem_singleton.mp h
      change 1 ≤ 2
      decide
  rw [feasible,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
  simp only [CNF.Satisfiable,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
    Clause.eval_nil,Bool.or_false,Bool.and_true,Bool.and_eq_true]

def liveLits (q : CNF Nat) : List Lit := q.flatten.dedup.filter (feasible (binary q))

def uncheckedRows (q : CNF Nat) : CNF Nat :=
  q.filter fun r => !JointPivot.implies (binary q,[r])

def prune (q : CNF Nat) : CNF Nat :=
  binary q ++ (uncheckedRows q).map (fun r => r.filter (liveLits q).contains)

theorem prune_eval (q : CNF Nat) (a : Nat → Bool) : (prune q).eval a = q.eval a := by
  have narrow : ∀ r ∈ binary q, r.length ≤ 2 :=
    fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  rw [Bool.eq_iff_iff,prune,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨base,rest⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    by_cases redundant : JointPivot.implies (binary q,[r]) = true
    · have yes := (JointPivot.implies_spec _ _ narrow).mp redundant a base
      exact (CNF.eval_eq_true_iff ..).mp yes r (by simp)
    · have pending : r ∈ uncheckedRows q := List.mem_filter.mpr ⟨used,by simp [redundant]⟩
      have solved := (CNF.eval_eq_true_iff ..).mp rest _ (List.mem_map_of_mem pending)
      obtain ⟨x,hx,ok⟩ := (Clause.eval_eq_true_iff ..).mp solved
      exact (Clause.eval_eq_true_iff ..).mpr ⟨x,(List.mem_filter.mp hx).1,ok⟩
  · intro solved
    have model := (CNF.eval_eq_true_iff ..).mp solved
    have base : (binary q).eval a = true := (CNF.eval_eq_true_iff ..).mpr
      (fun r used => model r (List.mem_filter.mp used).1)
    refine ⟨base,?_⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨raw,pending,rfl⟩ := List.mem_map.mp used
    have read := (List.mem_filter.mp pending).1
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp (model raw read)
    have live : l ∈ liveLits q := List.mem_filter.mpr
      ⟨List.mem_dedup.mpr (List.mem_flatten.mpr ⟨raw,read,hl⟩),
        (feasible_exact narrow _).mpr ⟨a,base,by simpa [Literal.eval] using yes⟩⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr live⟩,yes⟩

private theorem falsify_nontaut {r : Clause Nat} (proper : SignedPropagationSubstitution.tautology r = false) :
    r.eval (fun v => r.contains (v,false)) = false := by
  apply Bool.eq_false_iff.mpr
  intro model
  obtain ⟨⟨v,b⟩,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
  cases b
  · have bit : r.contains (v,false) = true := List.contains_iff_mem.mpr used
    change r.contains (v,false) = false at yes
    exact Bool.noConfusion (bit.symm.trans yes)
  · change r.contains (v,false) = true at yes
    have conflict : SignedPropagationSubstitution.tautology r = true :=
      List.any_eq_true.mpr ⟨(v,true),used,yes⟩
    simp [proper] at conflict

theorem prune_wide_fixed {q : CNF Nat} (wide : ∀ r ∈ q, 2 < r.length)
    (proper : ∀ r ∈ q, SignedPropagationSubstitution.tautology r = false) : prune q = q := by
  have noBase : binary q = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨part,small⟩ := List.mem_filter.mp hr
    exact (Nat.not_le_of_lt (wide r part)) (of_decide_eq_true small)
  have allLive : liveLits q = q.flatten.dedup := by
    apply List.filter_eq_self.mpr
    intro l _
    rw [noBase]
    exact (feasible_exact (by simp) l).mpr ⟨fun _ => l.2,rfl,by simp [Literal.eval]⟩
  have allRows : uncheckedRows q = q := by
    apply List.filter_eq_self.mpr
    intro r used
    rw [noBase,Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro claim
    let a : Nat → Bool := fun v => r.contains (v,false)
    have yes := (JointPivot.implies_spec [] [r] (by simp)).mp claim a rfl
    have pass := (CNF.eval_eq_true_iff ..).mp yes r (by simp)
    exact Bool.noConfusion ((falsify_nontaut (proper r used)).symm.trans pass)
  rw [prune,noBase,allRows,allLive,List.nil_append]
  conv_rhs => rw [← List.map_id q]
  apply List.map_congr_left
  intro r hr
  apply List.filter_eq_self.mpr
  intro l hl
  exact List.contains_iff_mem.mpr (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,hr,hl⟩))

def terminal (q : CNF Nat) : Option Bool :=
  let small := prune q
  if narrow small then some (TwoSAT.solve small) else none

theorem terminal_exact {q : CNF Nat} {out : Bool} (hit : terminal q = some out) :
    out = true ↔ q.Satisfiable := by
  by_cases finish : narrow (prune q) = true
  · have result : TwoSAT.solve (prune q) = out := by simpa [terminal,finish] using hit
    have width : ∀ r ∈ prune q, r.length ≤ 2 := by simpa [narrow,List.all_eq_true] using finish
    rw [← result,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
    simp only [CNF.Satisfiable,prune_eval]
  · simp [terminal,finish] at hit

theorem terminal_wide_declines {q : CNF Nat} (nonempty : q ≠ [])
    (wide : ∀ r ∈ q, 2 < r.length)
    (proper : ∀ r ∈ q, SignedPropagationSubstitution.tautology r = false) : terminal q = none := by
  have no : narrow q ≠ true := by
    intro short
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact (Nat.not_le_of_lt (wide r used)) (of_decide_eq_true (List.all_eq_true.mp short r used))
  simp [terminal,prune_wide_fixed wide proper,no]

def solve (q : CNF Nat) : Option Bool := (recover q).bind terminal

theorem solve_exact {q : CNF Nat} {out : Bool} (hit : solve q = some out) :
    out = true ↔ q.Satisfiable := by
  cases h : recover q with
  | none => simp [solve,h] at hit
  | some g =>
    exact (terminal_exact (by simpa [solve,h] using hit)).trans (recover_sat h)

def solveChoices (p : Choices) : Option Bool :=
  if shape p then
    let q := project p
    if narrow q then some (TwoSAT.solve q) else solve q
  else none

theorem solveChoices_exact {p : Choices} {out : Bool} (hit : solveChoices p = some out) :
    out = true ↔ (source p).Satisfiable := by
  by_cases checkedShape : shape p = true
  · by_cases closed : narrow (project p) = true
    · have old : run p = some out := by simpa [run,solveChoices,checkedShape,closed] using hit
      exact run_exact old
    · have new : solve (project p) = some out := by
        simpa [solveChoices,checkedShape,closed] using hit
      exact (solve_exact new).trans (project_sat (shape_exact.mp checkedShape))
  · simp [solveChoices,checkedShape] at hit

theorem solveChoices_retains {p : Choices} {out : Bool} (hit : run p = some out) :
    solveChoices p = some out := by
  by_cases checkedShape : shape p = true
  · by_cases closed : narrow (project p) = true
    · simpa [solveChoices,run,checkedShape,closed] using hit
    · simp [run,checkedShape,closed] at hit
  · simp [run,checkedShape] at hit

theorem solveChoices_after_unknown {p : Choices} (checkedShape : shape p = true)
    (old : run p = none) : solveChoices p = solve (project p) := by
  by_cases closed : narrow (project p) = true
  · simp [run,checkedShape,closed] at old
  · simp [solveChoices,checkedShape,closed]

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback
