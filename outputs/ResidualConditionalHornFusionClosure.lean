import ResidualConditionalHornPairedLadderFuseNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 4100000

abbrev Rule := Row × Row
abbrev Network := Rows × List Rule × Rows

def flip (l : Lit) : Lit := (l.1,!l.2)

def item (r : Row) (i : Nat) : Lit := r[i]?.getD (0,false)

def arrangements (r : Row) : Rows :=
  if r.length == 3 then
    let a := item r 0
    let b := item r 1
    let c := item r 2
    [[a,b,c],[b,a,c],[a,c,b],[c,a,b],[b,c,a],[c,b,a]]
  else []

theorem arrangement_exact {r q : Row} (used : q ∈ arrangements r) (a : Nat → Bool) :
    q.eval a = r.eval a := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  · simp [arrangements] at used
  · simp [arrangements] at used
  · simp [arrangements] at used
  · simp only [arrangements,item,List.length_cons,List.length_nil,zero_add,beq_self_eq_true,
      ite_true,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [Clause.eval_cons,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
  · simp [arrangements] at used

theorem arrangements_offer (a b c : Lit) : [a,b,c] ∈ arrangements [a,b,c] := by
  simp [arrangements,item]

def pairRule (u v : Row) : List Rule :=
  if u.length == 3 && v.length == 3 && u.take 2 == v.take 2 then
    [([flip (item u 2),flip (item v 2)],u.take 2)]
  else []

private theorem consequence_of_rule (a : Nat → Bool) {p q x y : Lit}
    (left : Clause.eval a [p,q,x] = true) (right : Clause.eval a [p,q,y] = true)
    (need : Clause.eval a [flip x,flip y] = true) : Clause.eval a [p,q] = true := by
  have neg (l : Lit) : (flip l).eval a = !(l.eval a) := by
    obtain ⟨v,b⟩ := l
    cases h : a v <;> cases b <;> simp [Literal.eval,flip,h]
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,neg] at *
  generalize p.eval a = bp at left right ⊢
  generalize q.eval a = bq at left right ⊢
  generalize x.eval a = bx at left need
  generalize y.eval a = by' at right need
  cases bp <;> cases bq <;> cases bx <;> cases by' <;> simp_all

theorem pair_rule_sound {u v : Row} {rule : Rule} (used : rule ∈ pairRule u v)
    {a : Nat → Bool} (left : u.eval a = true) (right : v.eval a = true)
    (need : rule.1.eval a = true) : rule.2.eval a = true := by
  simp only [pairRule] at used
  split at used
  next ok =>
    obtain rfl := List.mem_singleton.mp used
    have shape := Bool.and_eq_true_iff.mp ok
    have len := Bool.and_eq_true_iff.mp shape.1
    have ulen := beq_iff_eq.mp len.1
    have vlen := beq_iff_eq.mp len.2
    have agree := beq_iff_eq.mp shape.2
    rcases u with _ | ⟨p,_ | ⟨q,_ | ⟨x,_ | ⟨w,tail⟩⟩⟩⟩ <;>
      simp [List.length_cons] at ulen
    rcases v with _ | ⟨s,_ | ⟨t,_ | ⟨y,_ | ⟨w,tail⟩⟩⟩⟩ <;>
      simp [List.length_cons] at vlen
    obtain ⟨rfl,rfl⟩ : p = s ∧ q = t := by simpa using agree
    exact consequence_of_rule a left right need
  · exact (List.not_mem_nil used).elim

theorem pair_rule_width {u v : Row} {rule : Rule} (used : rule ∈ pairRule u v) :
    rule.2.length ≤ 2 := by
  unfold pairRule at used
  split at used
  · obtain rfl := List.mem_singleton.mp used
    simp
  · exact (List.not_mem_nil used).elim

def extract (f : Rows) : List Rule :=
  let layouts := f.flatMap arrangements
  (layouts.flatMap (fun u => layouts.flatMap (pairRule u))).dedup

theorem extract_sound {f : Rows} {rule : Rule} (seen : rule ∈ extract f)
    {a : Nat → Bool} (model : f.eval a = true) (premise : rule.1.eval a = true) :
    rule.2.eval a = true := by
  obtain ⟨u,hu,other⟩ := List.mem_flatMap.mp (List.mem_dedup.mp seen)
  obtain ⟨v,hv,hit⟩ := List.mem_flatMap.mp other
  obtain ⟨r,hr,fromR⟩ := List.mem_flatMap.mp hu
  obtain ⟨s,hs,fromS⟩ := List.mem_flatMap.mp hv
  have every := (CNF.eval_eq_true_iff ..).mp model
  exact pair_rule_sound hit ((arrangement_exact fromR a).trans (every _ hr))
    ((arrangement_exact fromS a).trans (every _ hs)) premise

theorem offered {f : Rows} {a b x y : Lit} (left : [a,b,x] ∈ f) (right : [a,b,y] ∈ f) :
    ([flip x,flip y],[a,b]) ∈ extract f := by
  apply List.mem_dedup.mpr
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_flatMap.mpr ⟨_,left,arrangements_offer ..⟩,List.mem_flatMap.mpr ?_⟩
  refine ⟨_,List.mem_flatMap.mpr ⟨_,right,arrangements_offer ..⟩,?_⟩
  simp [pairRule,item]

def binary (f : Rows) : Rows := f.filter (fun r => decide (r.length ≤ 2))

def prepare (f : Rows) : Network :=
  let seed := binary f
  let rules := extract f
  (seed,rules,(seed ++ rules.map Prod.snd).dedup)

def initial (p : Network) : Rows := p.2.2.filter p.1.contains

def keeps (p : Network) (old : Rows) (q : Row) : Bool :=
  old.contains q || p.2.1.any (fun rule => rule.2 == q && old.contains rule.1)

def step (p : Network) (old : Rows) : Rows := p.2.2.filter (keeps p old)

def after (p : Network) (n : Nat) : Rows := (step p)^[n] (initial p)

theorem after_succ (p : Network) (n : Nat) : after p (n+1) = step p (after p n) :=
  Function.iterate_succ_apply' ..

theorem after_sublist (p : Network) (n : Nat) : (after p n).Sublist p.2.2 := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n => rw [after_succ]; exact List.filter_sublist

theorem step_keeps {p : Network} {old : Rows} (sub : old.Sublist p.2.2) :
    old.Sublist (step p old) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨old,sub,(List.filter_eq_self.mpr ?_).symm⟩
  intro r hr
  simp [keeps,hr]

theorem step_fires {p : Network} {old : Rows} {rule : Rule}
    (live : rule ∈ p.2.1) (target : rule.2 ∈ p.2.2) (known : rule.1 ∈ old) :
    rule.2 ∈ step p old := by
  apply List.mem_filter.mpr
  refine ⟨target,Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨rule,live,?_⟩))⟩
  simp [known]

private theorem length_of_unfixed (p : Network) (i : Nat)
    (h : step p (after p i) ≠ after p i) : i ≤ (after p i).length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have different : step p (after p i) ≠ after p i := by
      intro eq
      apply h
      rw [after_succ,eq,eq]
    have grow := step_keeps (after_sublist p i)
    have size : (after p i).length < (step p (after p i)).length :=
      Nat.lt_of_not_ge (fun le => different (grow.eq_of_length_le le).symm)
    rw [after_succ]
    exact Nat.lt_of_le_of_lt (ih different) size

def close (p : Network) : Rows := after p p.2.2.length

theorem close_fixed (p : Network) : step p (close p) = close p := by
  by_contra h
  have full := length_of_unfixed p p.2.2.length h
  have room : (step p (close p)).length ≤ p.2.2.length := List.length_filter_le ..
  exact h ((step_keeps (after_sublist p p.2.2.length)).eq_of_length_le (room.trans full)).symm

theorem seed_in_close {f : Rows} {r : Row} (used : r ∈ binary f) : r ∈ close (prepare f) := by
  have initialUsed : r ∈ initial (prepare f) :=
    List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_append_left _ used),
      List.contains_iff_mem.mpr used⟩
  have survives (n : Nat) : r ∈ after (prepare f) n := by
    induction n with
    | zero => exact initialUsed
    | succ n ih => rw [after_succ]; exact (step_keeps (after_sublist _ n)).subset ih
  exact survives _

theorem close_fires {f : Rows} {r : Rule} (used : r ∈ extract f) (live : r.1 ∈ close (prepare f)) :
    r.2 ∈ close (prepare f) := by
  have target : r.2 ∈ (prepare f).2.2 :=
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map_of_mem used))
  rw [← close_fixed (prepare f)]
  exact step_fires used target live

theorem after_sound {f : Rows} {a : Nat → Bool} (model : f.eval a = true) (n : Nat) :
    (after (prepare f) n).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  induction n with
  | zero =>
    intro r used
    have inside := List.contains_iff_mem.mp (List.mem_filter.mp used).2
    exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp inside).1
  | succ n ih =>
    intro r used
    rw [after_succ] at used
    have fired := (List.mem_filter.mp used).2
    rcases Bool.or_eq_true_iff.mp fired with old | byRule
    · exact ih r (List.contains_iff_mem.mp old)
    · obtain ⟨rule,seen,spec⟩ := List.any_eq_true.mp byRule
      obtain ⟨target,premise⟩ := Bool.and_eq_true_iff.mp spec
      exact (beq_iff_eq.mp target) ▸ extract_sound seen model (ih _ (List.contains_iff_mem.mp premise))

theorem close_width (f : Rows) : ∀ r ∈ close (prepare f),r.length ≤ 2 := by
  intro r used
  have candidate := List.mem_dedup.mp ((after_sublist _ _).subset used)
  rcases List.mem_append.mp candidate with original | generated
  · exact of_decide_eq_true (List.mem_filter.mp original).2
  · obtain ⟨rule,fromRules,rfl⟩ := List.mem_map.mp generated
    obtain ⟨_,_,other⟩ := List.mem_flatMap.mp (List.mem_dedup.mp fromRules)
    obtain ⟨_,_,offered⟩ := List.mem_flatMap.mp other
    exact pair_rule_width offered

#print axioms arrangement_exact
#print axioms extract_sound
#print axioms offered
#print axioms close_fixed
#print axioms close_fires
#print axioms after_sound
#print axioms close_width

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure
