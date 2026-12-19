import ResidualScopeMomentBallSearch

/-! A failed exterior needs one representative for each distinct active inner clause. -/
namespace CanonicalResidual.PinSummary.ExteriorScope

open Cslib.Logic.PL

def inner (s : List Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => s.contains l.1)

def outer (s : List Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => !(s.contains l.1))

def blend (s : List Nat) (x a : Nat → Bool) (v : Nat) : Bool :=
  if s.contains v then x v else a v

def Universal (f : CNF Nat) (s : List Nat) : Prop :=
  ∀ a : Nat → Bool, ∃ x : Nat → Bool, f.eval (blend s x a) = true

def Fails (f : CNF Nat) (s : List Nat) (a : Nat → Bool) : Prop :=
  ∀ x : Nat → Bool, f.eval (blend s x a) = false

def WidthThree (f : CNF Nat) : Prop := ∀ r ∈ f, (r : Clause Nat).length ≤ 3

theorem eval_blend (s : List Nat) (x a : Nat → Bool) (r : Clause Nat) :
    r.eval (blend s x a) = ((inner s r).eval x || (outer s r).eval a) := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    have agree : Literal.eval (blend s x a) l =
        (if s.contains l.1 then Literal.eval x l else Literal.eval a l) := by
      by_cases h : l.1 ∈ s <;> simp [Literal.eval,blend,h]
    by_cases opened : l.1 ∈ s
    · simp [inner,outer,Clause.eval_cons,agree,opened] at ih ⊢
      rw [ih,Bool.or_assoc]
    · simp [inner,outer,Clause.eval_cons,agree,opened] at ih ⊢
      rw [ih]
      have permute : ∀ p q r : Bool, (p || (q || r)) = (q || (p || r)) := by decide
      apply permute

private theorem clause_lengths (s : List Nat) (r : Clause Nat) :
    (inner s r).length + (outer s r).length = r.length := by
  induction r with
  | nil => rfl
  | cons l tail ih =>
    by_cases h : l.1 ∈ s <;> simp [inner,outer,h] at ih ⊢ <;> omega

private def letters (s : List Nat) : List (Literal Nat) :=
  s.flatMap (fun v => [(v,false),(v,true)])

private def patterns (s : List Nat) : List (Clause Nat) :=
  [] :: ((letters s).map (fun l => [l]) ++ (letters s).flatMap (fun l => (letters s).map (fun u => [l,u])))

private theorem letters_count (s : List Nat) : (letters s).length = 2*s.length := by
  induction s with
  | nil => rfl
  | cons v rest ih =>
    simp [letters] at ih ⊢
    omega

private theorem pattern_count (s : List Nat) :
    (patterns s).length = 1 + 2*s.length + (2*s.length)^2 := by
  have pairs (l t : List (Literal Nat)) :
      (l.flatMap (fun a => t.map (fun b => [a,b]))).length = l.length*t.length := by
    induction l with
    | nil => simp
    | cons a tail ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simp only [patterns,List.length_cons,List.length_append,List.length_map,pairs,letters_count,Nat.pow_two]
  omega

private theorem mem_patterns (s : List Nat) (r : Clause Nat)
    (sym : ∀ l ∈ r, l.1 ∈ s) (size : r.length ≤ 2) : r ∈ patterns s := by
  have hit (l : Literal Nat) (in_ : l ∈ r) : l ∈ letters s := by
    obtain ⟨v,b⟩ := l
    apply List.mem_flatMap.mpr
    exact ⟨v,sym _ in_,by cases b <;> simp⟩
  cases r with
  | nil => exact List.mem_cons_self
  | cons l tail =>
    cases tail with
    | nil => exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨l,hit l (by simp),rfl⟩))
    | cons u rest =>
      have clear : rest = [] := by
        cases rest
        · rfl
        · simp at size
      subst rest
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨l,hit l (by simp),List.mem_map.mpr ⟨u,hit u (by simp),rfl⟩⟩))

def footprint (d : Nat) : Nat := 3*(1 + 2*d + (2*d)^2)

private def active (s : List Nat) (a : Nat → Bool) (r : Clause Nat) : Bool :=
  !(outer s r).isEmpty && !((outer s r).eval a)

private theorem active_iff {s : List Nat} {a : Nat → Bool} {r : Clause Nat} :
    active s a r = true ↔ outer s r ≠ [] ∧ (outer s r).eval a = false := by
  simp [active]

theorem false_clause {f : CNF Nat} {a : Nat → Bool} (fails : f.eval a = false) :
    ∃ r ∈ f, (r : Clause Nat).eval a = false := by
  classical
  by_contra! no
  have all := (CNF.eval_eq_true_iff ..).mpr (fun r hr => Bool.eq_true_of_not_eq_false (no r hr))
  rw [all] at fails
  contradiction

theorem failed_exterior_has_trace {f : CNF Nat} (wide : WidthThree f)
    {s : List Nat} {a : Nat → Bool} (fails : Fails f s a) :
    ∃ trace : List Nat, trace.length ≤ footprint s.length ∧ trace ⊆ f.distinctVars ∧
      (∀ v ∈ trace, v ∉ s) ∧ ∀ b : Nat → Bool, (∀ v ∈ trace, b v = a v) → Fails f s b := by
  classical
  let kinds : Finset (Clause Nat) := ((f.filter (active s a)).map (inner s)).toFinset
  have origins (q : kinds) : ∃ r ∈ f, active s a r = true ∧ inner s r = q.val := by
    have h : q.val ∈ (f.filter (active s a)).map (inner s) := List.mem_toFinset.mp q.property
    obtain ⟨r,used,eq⟩ := List.mem_map.mp h
    exact ⟨r,(List.mem_filter.mp used).1,(List.mem_filter.mp used).2,eq⟩
  choose rep used repActive repKind using origins
  let indices : List kinds := kinds.attach.toList
  let names (q : kinds) := (outer s (rep q)).map Prod.fst
  let trace := indices.flatMap names
  have enough : kinds.card ≤ (patterns s).length := by
    have fits : kinds ⊆ (patterns s).toFinset := by
      intro c member
      lift c to kinds using member
      rw [← repKind c]
      apply List.mem_toFinset.mpr
      apply mem_patterns
      · intro l seen
        exact List.contains_iff_mem.mp (List.mem_filter.mp seen).2
      · have count := clause_lengths s (rep c)
        have full := wide _ (used c)
        have pos := List.length_pos_iff.mpr (active_iff.mp (repActive c)).1
        omega
    exact (Finset.card_le_card fits).trans (List.toFinset_card_le _)
  have traceLen : trace.length ≤ footprint s.length := by
    have each (cells : List kinds) : (cells.flatMap names).length ≤ 3*cells.length := by
      induction cells with
      | nil => simp
      | cons q tail ih =>
        have cap : (names q).length ≤ 3 := by
          simp only [names,List.length_map]
          exact (List.length_filter_le _ _).trans (wide _ (used q))
        simp only [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    have bound := each indices
    have size : indices.length = kinds.card := by simp [indices]
    rw [size] at bound
    rw [footprint,← pattern_count s]
    exact bound.trans (Nat.mul_le_mul_left _ enough)
  have belongs {v : Nat} (h : v ∈ trace) : ∃ q : kinds, ∃ l ∈ outer s (rep q), l.1 = v := by
    obtain ⟨q,_,in_⟩ := List.mem_flatMap.mp h
    obtain ⟨l,lit,eq⟩ := List.mem_map.mp in_
    exact ⟨q,l,lit,eq⟩
  refine ⟨trace,traceLen,?_,?_,?_⟩
  · intro v h
    obtain ⟨q,l,lit,rfl⟩ := belongs h
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,used q,l.2,(List.mem_filter.mp lit).1⟩)
  · intro v h
    obtain ⟨q,l,lit,rfl⟩ := belongs h
    have bit := (List.mem_filter.mp lit).2
    simpa [List.contains_iff_mem] using bit
  · intro b agrees x
    apply Bool.eq_false_of_not_eq_true
    intro model
    obtain ⟨r,seen,reject⟩ := false_clause (fails x)
    rw [eval_blend,Bool.or_eq_false_iff] at reject
    by_cases empty : outer s r = []
    · have blocked := (CNF.eval_eq_true_iff ..).mp model r seen
      rw [eval_blend,reject.1,empty] at blocked
      contradiction
    · have keep : active s a r = true := active_iff.mpr ⟨empty,reject.2⟩
      have inKinds : inner s r ∈ kinds :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨seen,keep⟩,rfl⟩)
      let q : kinds := ⟨inner s r,inKinds⟩
      have same : (outer s (rep q)).eval b = (outer s (rep q)).eval a := by
        apply Clause.eval_congr
        intro l inClause
        apply agrees
        exact List.mem_flatMap.mpr ⟨q,by simp [indices],List.mem_map.mpr ⟨l,inClause,rfl⟩⟩
      have blocked := (CNF.eval_eq_true_iff ..).mp model (rep q) (used q)
      rw [eval_blend,repKind q,same,(active_iff.mp (repActive q)).2] at blocked
      change ((inner s r).eval x || false) = true at blocked
      rw [reject.1] at blocked
      contradiction

theorem trace_intersects_extension {f : CNF Nat} {s t trace : List Nat} {a : Nat → Bool}
    (holds : Universal f t) (include_ : s ⊆ t)
    (locked : ∀ b : Nat → Bool, (∀ v ∈ trace, b v = a v) → Fails f s b) :
    ∃ v ∈ trace, v ∈ t := by
  classical
  by_contra! absent
  obtain ⟨x,yes⟩ := holds a
  let exterior := blend t x a
  have fixed : ∀ v ∈ trace, exterior v = a v := by
    intro v hv
    simp [exterior,blend,absent v hv]
  have identical : blend s x exterior = exterior := by
    funext v
    by_cases h : v ∈ s
    · simp [exterior,blend,h,include_ h]
    · simp [blend,h]
  have no := locked exterior fixed x
  rw [identical,yes] at no
  contradiction

end CanonicalResidual.PinSummary.ExteriorScope
