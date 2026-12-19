import ResidualColourPairRigidRowValues
import ResidualAffineFrameRankOneNative

/-! A private selector for each residual choice avoids forming its product of binary clauses. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Eqn Equations)

def selector (ss : Supports) (i : Nat) : Nat := 2 * (ss.length + i) + 1

def branch (ss : Supports) (i : Nat) (side : Bool) (e : Eqn) : Clause Nat :=
  [(selector ss i,side),valueLiteral ss e]

def block (ss : Supports) (p : Choices × Nat) : CNF Nat :=
  (p.1.1.map (branch ss p.2 false)) ++ (p.1.2.map (branch ss p.2 true))

def clauses (ss : Supports) (qs : ChoicesList) : CNF Nat :=
  qs.zipIdx.flatMap (block ss)

def equations (ss : Supports) (g : Equations) : Equations :=
  g.map rename ++ ss.map (link ss)

def compile (s : State) : AffineAbsorption.State :=
  let ss := supports s.2
  (equations ss s.1,clauses ss s.2)

theorem clauses_length (ss : Supports) (qs : ChoicesList) :
    (clauses ss qs).length = (pool qs).length := by
  simp only [clauses,pool,List.length_flatMap,block,List.length_append,List.length_map]
  change (qs.zipIdx.map ((fun q : Choices => q.1.length + q.2.length) ∘ Prod.fst)).sum = _
  rw [← List.map_map]
  simp

theorem clauses_width (ss : Supports) (qs : ChoicesList) :
    ∀ r ∈ clauses ss qs,r.length ≤ 2 := by
  intro r hr
  obtain ⟨p,_,used⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp used with left | right
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp left
    exact le_rfl
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp right
    exact le_rfl

private theorem branch_eval (ss : Supports) (i : Nat) (v : Bool) (e : Eqn) (a : Nat → Bool) :
    Clause.eval a (branch ss i v e) = true ↔
      a (selector ss i) = v ∨ a (query ss e.vars) = e.rhs := by
  rw [Clause.eval_eq_true_iff]
  simp [branch,valueLiteral]

private theorem indexed {qs : ChoicesList} {q : Choices} (used : q ∈ qs) :
    ∃ i,(q,i) ∈ qs.zipIdx := by
  have seen : q ∈ qs.zipIdx.map Prod.fst := by simpa using used
  obtain ⟨⟨p,i⟩,hr,rfl⟩ := List.mem_map.mp seen
  exact ⟨i,hr⟩

private theorem equations_names {ss : Supports} {g : Equations}
    (v : Nat) (seen : v ∈ XORSAT.labels (equations ss g)) :
    v % 2 = 0 ∨ v / 2 < ss.length := by
  obtain ⟨e,present,used⟩ := XORSAT.mem_labels.mp seen
  rcases List.mem_append.mp present with guard | reads
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp guard
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp used
    left
    unfold original
    omega
  · obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp reads
    change v ∈ vs.map original ++ [query ss vs] at used
    rcases List.mem_append.mp used with old | new
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp old
      left
      unfold original
      omega
    · have h := List.idxOf_lt_length_of_mem hvs
      have eq := List.mem_singleton.mp new
      right
      rw [eq]
      unfold query
      omega

private theorem pair_mem_pool {qs : ChoicesList} {q : Choices} (used : q ∈ qs)
    {e : Eqn} (inPair : e ∈ q.1 ++ q.2) : e.vars ∈ supports qs :=
  List.mem_map_of_mem (List.mem_flatMap.mpr ⟨q,used,inPair⟩)

private theorem block_product {ss : Supports} {q : Choices} {i : Nat} {a : Nat → Bool}
    (fit : (block ss (q,i)).eval a = true) :
    (pairClauses ss q).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
  have test := (CNF.eval_eq_true_iff ..).mp fit
  have left := (branch_eval ss i false e a).mp (test _ (List.mem_append_left _ (List.mem_map_of_mem he)))
  have right := (branch_eval ss i true f a).mp (test _ (List.mem_append_right _ (List.mem_map_of_mem hf)))
  rw [Clause.eval_eq_true_iff]
  have values : a (query ss e.vars) = e.rhs ∨ a (query ss f.vars) = f.rhs := by
    cases bit : a (selector ss i)
    · exact .inr (right.resolve_left (by simp [bit]))
    · exact .inl (left.resolve_left (by simp [bit]))
  simpa [valueLiteral] using values

theorem clauses_forget (ss : Supports) (qs : ChoicesList) (a : Nat → Bool)
    (fit : (clauses ss qs).eval a = true) :
    (RowValues.clauses ss qs).eval a = true := by
  simp only [RowValues.clauses,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  intro q used
  obtain ⟨i,labeled⟩ := indexed used
  exact (CNF.eval_eq_true_iff ..).mp (block_product ((CNF.eval_eq_true_iff ..).mpr
    (fun _ hr => (CNF.eval_eq_true_iff ..).mp fit _ (List.mem_flatMap.mpr ⟨_,labeled,hr⟩))))

private theorem product_exact (ss : Supports) (q : Choices) (a : Nat → Bool) :
    (pairClauses ss q).eval a = true ↔
      (∀ e ∈ q.1, a (query ss e.vars) = e.rhs) ∨ (∀ e ∈ q.2, a (query ss e.vars) = e.rhs) := by
  have eval : (pairClauses ss q).eval a = true ↔
      ∀ e ∈ q.1, ∀ f ∈ q.2, a (query ss e.vars) = e.rhs ∨ a (query ss f.vars) = f.rhs := by
    simp only [CNF.eval_eq_true_iff,pairClauses,List.forall_mem_flatMap,List.forall_mem_map]
    simp [valueLiteral]
  rw [eval]
  constructor
  · intro all
    classical
    by_cases ok : ∀ e ∈ q.1, a (query ss e.vars) = e.rhs
    · exact .inl ok
    · push Not at ok
      obtain ⟨e,he,bad⟩ := ok
      exact .inr (fun f hf => (all e he f hf).resolve_left bad)
  · rintro (ok | ok) e he f hf
    · exact .inl (ok e he)
    · exact .inr (ok f hf)

private theorem choose_model {qs : ChoicesList} {a : Nat → Bool}
    (fit : (RowValues.clauses (supports qs) qs).eval a = true) :
    ∃ b : Nat → Bool, (clauses (supports qs) qs).eval b = true ∧
      ∀ v, v % 2 = 0 ∨ v / 2 < (supports qs).length → b v = a v := by
  classical
  let ss := supports qs
  let choose (q : Choices) : Bool := decide (∀ e ∈ q.1,a (query ss e.vars) = e.rhs)
  let b (v : Nat) : Bool := if v % 2 = 0 ∨ v / 2 < ss.length then a v
    else choose (qs[v / 2 - ss.length]?.getD ([],[]))
  have keep (v : Nat) (h : v % 2 = 0 ∨ v / 2 < ss.length) : b v = a v := ite_eq_left h
  have reads {q : Choices} (h : q ∈ qs) {e : Eqn} (he : e ∈ q.1 ++ q.2) :
      b (query ss e.vars) = a (query ss e.vars) := by
    have inSS : e.vars ∈ ss := pair_mem_pool h he
    have short := List.idxOf_lt_length_of_mem inSS
    apply keep
    right
    unfold query
    omega
  refine ⟨b,?_,keep⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨q,i⟩,used,within⟩ := List.mem_flatMap.mp hr
  obtain ⟨hi,hq⟩ := List.mem_zipIdx' used
  have inList : q ∈ qs := by rw [hq]; exact List.getElem_mem hi
  have leftOrRight := (product_exact ss q a).mp ((CNF.eval_eq_true_iff ..).mpr
    (fun _ h => (CNF.eval_eq_true_iff ..).mp fit _ (List.mem_flatMap.mpr ⟨q,inList,h⟩)))
  have picked : b (selector ss i) = choose q := by
    have index : selector ss i / 2 = ss.length + i := by unfold selector; omega
    have notOld : ¬ (selector ss i % 2 = 0 ∨ selector ss i / 2 < ss.length) := by
      rw [index]
      unfold selector
      omega
    calc
      b (selector ss i) = choose (qs[selector ss i / 2 - ss.length]?.getD ([],[])) :=
        ite_eq_right notOld
      _ = choose q := by simp only [index,Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi,← hq,Option.getD_some]
  by_cases live : ∀ e ∈ q.1,a (query ss e.vars) = e.rhs
  · have on : b (selector ss i) = true := picked.trans (decide_eq_true live)
    rcases List.mem_append.mp within with left | right
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp left
      exact (branch_eval ..).mpr (.inr ((reads inList (List.mem_append_left _ he)).trans (live e he)))
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp right
      exact (branch_eval ..).mpr (.inl on)
  · have off : b (selector ss i) = false := picked.trans (decide_eq_false live)
    rcases List.mem_append.mp within with left | right
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp left
      exact (branch_eval ..).mpr (.inl off)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp right
      exact (branch_eval ..).mpr (.inr ((reads inList (List.mem_append_right _ he)).trans
        (leftOrRight.resolve_left live e he)))

open PhaseJoin.AffineClauseVolume (Satisfiable)

theorem compile_equiv (s : State) : Satisfiable (compile s) ↔ Satisfiable (RowValues.compile s) := by
  constructor
  · rintro ⟨a,frame,fit⟩
    exact ⟨a,frame,clauses_forget _ _ _ fit⟩
  · rintro ⟨a,frame,fit⟩
    obtain ⟨b,model,agree⟩ := choose_model fit
    refine ⟨b,?_,model⟩
    intro e used
    have same : e.vars.map b = e.vars.map a :=
      List.map_congr_left (fun v hv => agree v (equations_names v (XORSAT.mem_labels.mpr ⟨e,used,hv⟩)))
    change (e.vars.map b).sum = e.rhs
    rw [same]
    exact frame e used

theorem compile_sat (s : State) : Satisfiable (compile s) ↔ ∃ a,Satisfies s a :=
  (compile_equiv s).trans (RowValues.compile_sat s)

def primary (s : State) : Option Bool :=
  (Contextual.decideState s).orElse fun _ => AffineFrameRankOne.solveState (compile s)

def solveState (s : State) : Option Bool :=
  (primary s).orElse fun _ => RowValues.solveState s

theorem primary_exact {s : State} {b : Bool} (result : primary s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases before : Contextual.decideState s with
  | some k => exact Contextual.decide_state_exact (by simpa [primary,before] using result)
  | none => exact (AffineFrameRankOne.solveState_exact (by simpa [primary,before] using result)).trans (compile_sat s)

theorem solve_state_exact {s : State} {b : Bool} (result : solveState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases found : primary s with
  | none => exact RowValues.solve_state_exact (by simpa [solveState,found] using result)
  | some k => exact primary_exact (by simpa [solveState,found] using result)

theorem solve_state_preserves {s : State} {b : Bool} (before : RowValues.solveState s = some b) :
    solveState s = some b := by
  cases found : primary s with
  | none => simpa [solveState,found] using before
  | some k =>
    have same : k = b := Bool.eq_iff_iff.mpr ((primary_exact found).trans (RowValues.solve_state_exact before).symm)
    simp [solveState,found,same]

def solveBoard (qs : ChoicesList) : Option Bool := solveState (close qs)

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (got : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a :=
  (solve_state_exact got).trans (exists_congr (close_exact qs))

theorem solve_board_preserves {qs : ChoicesList} {b : Bool} (before : RowValues.solveBoard qs = some b) :
    solveBoard qs = some b := solve_state_preserves before

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors
