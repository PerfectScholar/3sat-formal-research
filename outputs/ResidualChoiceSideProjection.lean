import ResidualChoiceBipartite
import ResidualLocalBinary
import ResidualConflictTransversalInput

/-! Project an entire independent side of the row-conflict problem at once.
Learn shared blockers by intersection before distributing the remaining menus. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection

open Cslib.Logic.PL Cslib.Complexity

def positive (rs : Rows) : CNF Nat := rs.map (List.map (·,true))
def negative (rs : Rows) : CNF Nat := rs.map (List.map (·,false))

def source (p : Choices) : CNF Nat :=
  positive (p.2.1 ++ p.2.2) ++ negative (p.1.map fun e => [e.1,e.2])

structure Oriented (p : Choices) : Prop where
  disjoint : ∀ x ∈ p.2.1.flatten, x ∉ p.2.2.flatten
  cross : ∀ e ∈ p.1, e.1 ∈ p.2.1.flatten ∧ e.2 ∈ p.2.2.flatten
  width : ∀ r ∈ p.2.2, r.length ≤ 3

def shape (p : Choices) : Bool :=
  (p.2.1.flatten.all fun x => !p.2.2.flatten.contains x) &&
    (p.1.all fun e => p.2.1.flatten.contains e.1 && p.2.2.flatten.contains e.2) &&
    (p.2.2.all fun r => decide (r.length ≤ 3))

private theorem contains_false {xs : Row} {x : Nat} : xs.contains x = false ↔ x ∉ xs :=
  Bool.eq_false_iff.trans (not_congr List.contains_iff_mem)

theorem shape_exact {p : Choices} : shape p = true ↔ Oriented p := by
  simp only [shape,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',contains_false,
    List.contains_iff_mem,decide_eq_true_eq]
  exact ⟨fun ⟨⟨d,c⟩,w⟩ => ⟨d,c,w⟩,fun h => ⟨⟨h.disjoint,h.cross⟩,h.width⟩⟩

def common (p : Choices) (x : Nat) : Bool :=
  p.2.2.any fun r => r.all fun y => p.1.contains (x,y)

def units (p : Choices) : Row := p.2.1.flatten.filter (common p)

def keep (xs : Row) (ls : Rows) : Rows := ls.map fun r => r.filter fun x => !xs.contains x

def blockers (xs : Row) (es : Edges) (v : Nat) : Row := xs.filter fun x => es.contains (x,v)

def prepend (xs : Row) (r : Rows) : Rows := xs.flatMap fun x => r.map (x :: ·)

/-- Fuel bounds the product's arity even on an input which fails the shape check. -/
def tuples (xs : Row) (es : Edges) : Nat → Row → Rows
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | _ + 1, [] => [[]]
  | k + 1, y :: ys => prepend (blockers xs es y) (tuples xs es k ys)

def forbidden (xs : Row) (es : Edges) (rs : Rows) : Rows :=
  rs.flatMap fun r => (tuples xs es 3 r).map List.dedup

def project (p : Choices) : CNF Nat :=
  let pinned := units p
  let live := keep pinned p.2.1
  positive live ++ negative (pinned.map (fun x => [x])) ++
    negative (forbidden live.flatten p.1 p.2.2)

def available (xs : Row) (es : Edges) (a : Nat → Bool) (y : Nat) : Bool :=
  (blockers xs es y).all fun x => !a x

def lift (p : Choices) (a : Nat → Bool) (v : Nat) : Bool :=
  if p.2.1.flatten.contains v then a v
  else p.2.2.flatten.contains v && available p.2.1.flatten p.1 a v

private theorem positive_exact (a : Nat → Bool) (rs : Rows) :
    (positive rs).eval a = true ↔ ConflictTransversal.Meets a rs := by
  simp [positive,ConflictTransversal.Meets,CNF.eval,Clause.eval,List.all_map,List.any_map,
    Function.comp_def,List.all_eq_true,List.any_eq_true,Literal.eval]

private theorem negative_exact (a : Nat → Bool) (rs : Rows) :
    (negative rs).eval a = true ↔ ∀ r ∈ rs, ∃ x ∈ r, a x = false := by
  simp [negative,CNF.eval,Clause.eval,List.all_map,List.any_map,Function.comp_def,
    List.all_eq_true,List.any_eq_true,Literal.eval]

theorem source_exact (a : Nat → Bool) (p : Choices) :
    (source p).eval a = true ↔
      ConflictTransversal.Meets a p.2.1 ∧ ConflictTransversal.Meets a p.2.2 ∧
      ConflictTransversal.Independent a p.1 := by
  rw [source,CNF.eval_append,Bool.and_eq_true,positive_exact,negative_exact]
  simp only [ConflictTransversal.Meets,ConflictTransversal.Independent,List.mem_append,
    List.forall_mem_map,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨yes,edge⟩
    refine ⟨fun r h => yes r (Or.inl h),fun r h => yes r (Or.inr h),?_⟩
    intro e he left
    obtain ⟨x,hx,val⟩ := edge e he
    rcases hx with rfl | rfl
    · simp [left] at val
    · exact val
  · rintro ⟨left,right,edge⟩
    refine ⟨fun r h => h.elim (left r) (right r),?_⟩
    intro e he
    cases h : a e.1
    · exact ⟨e.1,Or.inl rfl,h⟩
    · exact ⟨e.2,Or.inr rfl,edge e he h⟩

theorem available_exact {xs : Row} {es : Edges} {a : Nat → Bool} {y : Nat} :
    available xs es a y = true ↔ ∀ x ∈ xs, (x,y) ∈ es → a x = false := by
  simp only [available,blockers,List.all_eq_true,List.mem_filter,List.contains_iff_mem,
    Bool.not_eq_true',and_imp]

private theorem blocked_exact {xs : Row} {es : Edges} {a : Nat → Bool} {y : Nat} :
    available xs es a y = false ↔ ∃ x ∈ blockers xs es y, a x = true := by
  simp [available,List.all_eq_false]

private theorem tuple_obstructed (xs : Row) (es : Edges) (a : Nat → Bool)
    {r : Row} {k : Nat} (small : r.length ≤ k) :
    (∃ t ∈ tuples xs es k r, ∀ x ∈ t, a x = true) ↔
      ∀ y ∈ r, available xs es a y = false := by
  induction r generalizing k with
  | nil => cases k <;> simp [tuples]
  | cons y ys ih =>
    cases k with
    | zero => simp at small
    | succ k =>
      have tail : ys.length ≤ k := by simpa using small
      rw [List.forall_mem_cons,blocked_exact,← ih tail]
      simp only [tuples,prepend,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨_,⟨x,hx,t,ht,rfl⟩,both⟩
        obtain ⟨isTrue,rest⟩ := List.forall_mem_cons.mp both
        exact ⟨⟨x,hx,isTrue⟩,t,ht,rest⟩
      · rintro ⟨⟨x,hx,isTrue⟩,t,ht,rest⟩
        exact ⟨x :: t,⟨x,hx,t,ht,rfl⟩,List.forall_mem_cons.mpr ⟨isTrue,rest⟩⟩

private theorem blocker_clauses (xs : Row) (rs : Rows) (es : Edges) (a : Nat → Bool)
    (small : ∀ r ∈ rs, r.length ≤ 3) :
    (negative (forbidden xs es rs)).eval a = true ↔
      ∀ r ∈ rs, ∃ y ∈ r, available xs es a y = true := by
  rw [negative_exact]
  simp only [forbidden,List.forall_mem_flatMap,List.forall_mem_map,List.mem_dedup]
  refine forall_congr' fun r => ?_
  refine imp_congr_right fun hr => ?_
  rw [← not_iff_not]
  push Not
  simpa only [Bool.not_eq_true, Bool.not_eq_false] using (tuple_obstructed xs es a (small r hr))

private theorem kept_exact {xs : Row} {ls : Rows} {v : Nat} :
    v ∈ (keep xs ls).flatten ↔ v ∈ ls.flatten ∧ v ∉ xs := by
  constructor
  · intro used
    obtain ⟨_,matched,there⟩ := List.mem_flatten.mp used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp matched
    obtain ⟨hit,miss⟩ := List.mem_filter.mp there
    exact ⟨List.mem_flatten.mpr ⟨r,hr,hit⟩,contains_false.mp (by simpa only [Bool.not_eq_true'] using miss)⟩
  · rintro ⟨used,outside⟩
    obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp used
    exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hr,
      List.mem_filter.mpr ⟨hit,by simpa only [Bool.not_eq_true'] using contains_false.mpr outside⟩⟩

private theorem lift_left (p : Choices) (a : Nat → Bool) {v : Nat} (used : v ∈ p.2.1.flatten) :
    lift p a v = a v := by simp only [lift,List.contains_iff_mem.mpr used,ite_true]

private theorem lift_right {p : Choices} (sh : Oriented p) (a : Nat → Bool) {v : Nat}
    (used : v ∈ p.2.2.flatten) : lift p a v = available p.2.1.flatten p.1 a v := by
  have outside : v ∉ p.2.1.flatten := fun h => sh.disjoint v h used
  simp only [lift,contains_false.mpr outside,Bool.false_eq_true,ite_false,
    List.contains_iff_mem.mpr used,Bool.true_and]

private theorem pinned_exact (p : Choices) (a : Nat → Bool) :
    (negative ((units p).map fun x => [x])).eval a = true ↔ ∀ x ∈ units p, a x = false := by
  simp [negative_exact]

private theorem pinned_from_model {p : Choices} {a : Nat → Bool} (sat : (source p).eval a = true)
    {x : Nat} (pin : x ∈ units p) : a x = false := by
  have base := (source_exact a p).mp sat
  have found := (List.mem_filter.mp pin).2
  obtain ⟨r,hr,full⟩ := List.any_eq_true.mp found
  obtain ⟨y,hy,chosen⟩ := base.2.1 r hr
  have edge := List.contains_iff_mem.mp (List.all_eq_true.mp full y hy)
  cases h : a x
  · rfl
  · exact (Bool.noConfusion (chosen.symm.trans (base.2.2 (x,y) edge h)))

theorem project_exact {p : Choices} (sh : Oriented p) (a : Nat → Bool) :
    (project p).eval a = true ↔
      ∃ b : Nat → Bool, (source p).eval b = true ∧ ∀ v ∈ p.2.1.flatten, b v = a v := by
  simp only [project,CNF.eval_append,Bool.and_eq_true,positive_exact,pinned_exact,
    blocker_clauses _ _ _ _ sh.width]
  constructor
  · rintro ⟨⟨left,pinned⟩,right⟩
    refine ⟨lift p a, (source_exact _ _).mpr ⟨?_,?_,?_⟩,fun _ => lift_left p a⟩
    · intro r hr
      obtain ⟨v,hv,yes⟩ := left (r.filter fun x => !(units p).contains x) (List.mem_map_of_mem hr)
      have hit := (List.mem_filter.mp hv).1
      exact ⟨v,hit,(lift_left p a (List.mem_flatten.mpr ⟨r,hr,hit⟩)).trans yes⟩
    · intro r hr
      obtain ⟨y,hy,ok⟩ := right r hr
      have complete : available p.2.1.flatten p.1 a y = true := by
        apply available_exact.mpr
        intro x seen edge
        by_cases dead : x ∈ units p
        · exact pinned x dead
        · exact available_exact.mp ok x (kept_exact.mpr ⟨seen,dead⟩) edge
      exact ⟨y,hy,(lift_right sh a (List.mem_flatten.mpr ⟨r,hr,hy⟩)).trans complete⟩
    · intro e he hv
      obtain ⟨left,right⟩ := sh.cross e he
      have yes : a e.1 = true := (lift_left p a left).symm.trans hv
      rw [lift_right sh a right]
      cases av : available p.2.1.flatten p.1 a e.2
      · rfl
      · exact (Bool.noConfusion ((available_exact.mp av e.1 left (by simpa using he)).symm.trans yes))
  · rintro ⟨b,hb,agree⟩
    have orig := (source_exact b p).mp hb
    have pinned (x : Nat) (hx : x ∈ units p) : a x = false :=
      (agree x (List.mem_filter.mp hx).1).symm.trans (pinned_from_model hb hx)
    refine ⟨⟨?_,pinned⟩,?_⟩
    · intro q hq
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      obtain ⟨x,hx,yes⟩ := orig.1 r hr
      have ax := (agree x (List.mem_flatten.mpr ⟨r,hr,hx⟩)).symm.trans yes
      exact ⟨x,List.mem_filter.mpr ⟨hx,by
        simp only [Bool.not_eq_true',contains_false]
        intro dead
        simp [pinned x dead] at ax⟩,ax⟩
    · intro r hr
      obtain ⟨y,hy,yes⟩ := orig.2.1 r hr
      refine ⟨y,hy,available_exact.mpr ?_⟩
      intro x hx edge
      have sideX := (kept_exact.mp hx).1
      cases aVal : a x
      · rfl
      · have left : b x = true := (agree x sideX).trans aVal
        have right := orig.2.2 (x,y) edge left
        simp [yes] at right

theorem project_sat {p : Choices} (sh : Oriented p) :
    (project p).Satisfiable ↔ (source p).Satisfiable := by
  constructor
  · rintro ⟨a,sat⟩
    obtain ⟨b,yes,_⟩ := (project_exact sh a).mp sat
    exact ⟨b,yes⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(project_exact sh a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

private theorem prepend_count (xs : Row) (rs : Rows) :
    (prepend xs rs).length = xs.length * rs.length := by
  simp [prepend,List.length_flatMap]

private theorem tuple_count (xs : Row) (es : Edges) (k : Nat) (r : Row) :
    (tuples xs es k r).length ≤ (xs.length + 1)^k := by
  induction k generalizing r with
  | zero => cases r <;> simp [tuples]
  | succ k ih =>
    cases r with
    | nil =>
      change 1 ≤ (xs.length + 1)^(k+1)
      exact Nat.succ_le_iff.mpr (pow_pos (Nat.zero_lt_succ _) _)
    | cons v tail =>
      rw [tuples,prepend_count,Nat.pow_succ']
      apply Nat.mul_le_mul _ (ih tail)
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_succ _)

theorem forbidden_count (xs : Row) (es : Edges) (rs : Rows) :
    (forbidden xs es rs).length ≤ rs.length * (xs.length + 1)^3 := by
  induction rs with
  | nil => simp [forbidden]
  | cons r tail ih =>
    simp only [forbidden,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      at ih ⊢
    exact (Nat.add_le_add (tuple_count xs es 3 r) ih).trans (by rw [Nat.add_comm])

def narrow (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def run (p : Choices) : Option Bool :=
  if shape p then
    let q := project p
    if narrow q then some (TwoSAT.solve q) else none
  else none

theorem run_exact {p : Choices} {out : Bool} (hit : run p = some out) :
    out = true ↔ (source p).Satisfiable := by
  by_cases orient : shape p = true
  · by_cases width : narrow (project p) = true
    · have result : TwoSAT.solve (project p) = out := by simpa [run,orient,width] using hit
      rw [← result,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
      have small : ∀ r ∈ project p, r.length ≤ 2 := by simpa [narrow,List.all_eq_true] using width
      exact (and_iff_right small).trans (project_sat (shape_exact.mp orient))
    · simp [run,orient,width] at hit
  · simp [run,orient] at hit

def invert (f : CNF Nat) : CNF Nat := f.map (List.map fun l => (l.1,!l.2))

private theorem flip_eval (a : Nat → Bool) (l : Literal Nat) :
    Literal.eval a (l.1,!l.2) = Literal.eval (fun v => !a v) l := by
  rcases l with ⟨v,s⟩
  cases h : a v <;> cases s <;> simp [Literal.eval,h]

theorem invert_exact (f : CNF Nat) (a : Nat → Bool) :
    (invert f).eval a = f.eval (fun v => !a v) := by
  simp only [invert,CNF.eval,List.all_map]
  apply congrArg (List.all f)
  funext r
  simp only [Function.comp_apply,Clause.eval,List.any_map]
  apply congrArg (List.any r)
  funext l
  exact flip_eval a l

theorem invert_sat (f : CNF Nat) : (invert f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,(invert_exact f a).symm.trans h⟩
  · rintro ⟨a,h⟩
    exact ⟨fun v => !a v,by simpa [invert_exact] using h⟩

/-- Read a proposed orientation from the literal order in the directed denial rows. -/
def starts (sinks r : Row) : Bool := r.all (fun v => !sinks.contains v)

def splitGraph (g : ConflictTransversal.Instance Nat) : Choices :=
  let sinks := g.2.map Prod.snd
  (g.2,g.1.filter (starts sinks),g.1.filter (fun r => !starts sinks r))

theorem splitGraph_sat (g : ConflictTransversal.Instance Nat) :
    (source (splitGraph g)).Satisfiable ↔ ConflictTransversal.HasTransversal g := by
  apply exists_congr
  intro a
  simp only [source_exact,splitGraph,ConflictTransversal.Meets]
  constructor
  · rintro ⟨left,right,clear⟩
    refine ⟨?_,clear⟩
    intro r hr
    cases place : starts (g.2.map Prod.snd) r
    · exact right r (List.mem_filter.mpr ⟨hr,by simp [place]⟩)
    · exact left r (List.mem_filter.mpr ⟨hr,place⟩)
  · rintro ⟨rows,clear⟩
    exact ⟨fun r hr => rows r (List.mem_filter.mp hr).1,fun r hr => rows r (List.mem_filter.mp hr).1,clear⟩

def tryCNF (f : CNF Nat) : Option Bool :=
  (ConflictTransversal.decode (invert f)).elim none (fun g => run (splitGraph g))

theorem tryCNF_exact {f : CNF Nat} {out : Bool} (hit : tryCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases decoded : ConflictTransversal.decode (invert f) with
  | none => simp [tryCNF,decoded] at hit
  | some g =>
    have answer : run (splitGraph g) = some out := by simpa [tryCNF,decoded] using hit
    exact (run_exact answer).trans ((splitGraph_sat g).trans
      ((ConflictTransversal.decode_exact decoded).trans (invert_sat f)))

def solveCNF (f : CNF Nat) : Option Bool :=
  if (ChoiceBipartite.solve f).isSome then some true else tryCNF f

theorem solveCNF_retains {f : CNF Nat} {xs : Row} (found : ChoiceBipartite.solve f = some xs) :
    solveCNF f = some true := by simp [solveCNF,found]

theorem solveCNF_exact {f : CNF Nat} {out : Bool} (hit : solveCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases found : ChoiceBipartite.solve f with
  | none => exact tryCNF_exact (by simpa [solveCNF,found] using hit)
  | some witness =>
    have yes : out = true := by simpa [solveCNF,found,eq_comm] using hit
    exact ⟨fun _ => ⟨(witness.contains ·),solve_model found⟩,fun _ => yes⟩

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection
