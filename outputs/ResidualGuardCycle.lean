import ResidualCommonPivot

/-! A guarded parity cycle needs an unbounded group for exact binary shortening. -/
namespace CanonicalResidual.GuardCycle

open Cslib.Logic.PL

def edge (n i : Nat) : CNF Nat :=
  if i + 1 < n then
    [[(i+1,false),(i+2,true)],[(i+1,true),(i+2,false)]]
  else
    [[(i+1,true),(1,true)],[(i+1,false),(1,false)]]

def guardedRows (n i : Nat) : CNF Nat := (edge n i).map fun r => (0,false) :: r

def cycle (n : Nat) : CNF Nat := (List.range n).flatMap (guardedRows n)

theorem edge_eval (n i : Nat) (a : Nat → Bool) :
    (edge n i).eval a = true ↔
      if i+1 < n then a (i+1) = a (i+2) else a (i+1) ≠ a 1 := by
  unfold edge
  split
  · cases h : a (i+1) <;> cases j : a (i+2) <;>
      simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,h,j]
  · cases h : a (i+1) <;> cases j : a 1 <;>
      simp [CNF.eval_cons,Clause.eval_cons,Literal.eval,h,j]

private theorem row_origin {n : Nat} {r : Clause Nat} (used : r ∈ cycle n) :
    ∃ i < n, r ∈ guardedRows n i := by
  obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp used
  exact ⟨i,List.mem_range.mp hi,hr⟩

private theorem row_mem {n i : Nat} {r : Clause Nat} (hi : i < n) (hr : r ∈ guardedRows n i) :
    r ∈ cycle n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩

theorem width (n : Nat) : ∀ r ∈ cycle n, r.length = 3 := by
  intro r used
  obtain ⟨i,_,inGroup⟩ := row_origin used
  by_cases h : i+1 < n <;> simp [guardedRows,edge,h] at inGroup <;>
    rcases inGroup with rfl | rfl <;> rfl

theorem common_zero (n : Nat) : CommonPivot.common (cycle n) 0 = true := by
  apply (CommonPivot.common_iff _ _).mpr
  intro r hr
  obtain ⟨i,_,hi⟩ := row_origin hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  exact ⟨(0,false),List.mem_cons_self,rfl⟩

private theorem guarded_on {a : Nat → Bool} (on : a 0 = true) (n i : Nat) :
    (guardedRows n i).eval a = true ↔ (edge n i).eval a = true := by
  simp [CNF.eval_eq_true_iff,guardedRows,Clause.eval_cons,on]

private theorem off_model (n : Nat) {a : Nat → Bool} (off : a 0 = false) :
    (cycle n).eval a = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro r used
  obtain ⟨i,_,hi⟩ := row_origin used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
  simp [Clause.eval_cons,off]

theorem full_summary {n : Nat} (enough : 3 ≤ n) (a : Nat → Bool) :
    (cycle n).eval a = true ↔ a 0 = false := by
  refine ⟨fun model => ?_,off_model n⟩
  cases on : a 0
  · rfl
  exfalso
  have parity (i : Nat) (hi : i < n) := (edge_eval n i a).mp
    ((guarded_on on n i).mp ((CNF.eval_eq_true_iff _ _).mpr fun r hr =>
      (CNF.eval_eq_true_iff _ _).mp model r (row_mem hi hr)))
  have eqFirst (i : Nat) (hi : i < n) : a (i+1) = a 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have below : i+1 < n := hi
      have eq : a (i+1) = a (i+2) := by simpa [below] using parity i (by omega)
      exact eq.symm.trans (ih (by omega))
  have last : n-1+1 = n := by omega
  have close := parity (n-1) (by omega)
  rw [last, ite_eq_right (Nat.lt_irrefl n)] at close
  exact close (by simpa only [last] using eqFirst (n-1) (by omega))

private theorem row_form {n : Nat} (enough : 3 ≤ n) {r : Clause Nat} (used : r ∈ cycle n) :
    ∃ u w p q, r = [(0,false),(u,p),(w,q)] ∧ u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w := by
  obtain ⟨i,hi,inGroup⟩ := row_origin used
  by_cases h : i+1 < n
  · simp [guardedRows,edge,h] at inGroup
    rcases inGroup with rfl | rfl <;> exact ⟨_,_,_,_,rfl,by omega,by omega,by omega⟩
  · simp [guardedRows,edge,h] at inGroup
    rcases inGroup with rfl | rfl <;> exact ⟨_,_,_,_,rfl,by omega,by omega,by omega⟩

private theorem missingEdge {n : Nat} {todo : CNF Nat} (sub : todo ⊆ cycle n)
    (short : todo.length < n) :
    ∃ p < n, ∀ r ∈ todo, ∃ i < n, i ≠ p ∧ r ∈ guardedRows n i := by
  classical
  have origins (r : ↥todo.toFinset) := row_origin (sub (List.mem_toFinset.mp r.property))
  let chosen (r : ↥todo.toFinset) := Classical.choose (origins r)
  let used := todo.toFinset.attach.image chosen
  have small : used.card ≤ todo.length := Finset.card_image_le.trans
    (by simpa only [Finset.card_attach] using List.toFinset_card_le (l := todo))
  have miss : ¬Finset.range n ⊆ used := by
    intro contained
    have ge := Finset.card_le_card contained
    rw [Finset.card_range] at ge
    omega
  obtain ⟨p,hp,absent⟩ := Finset.not_subset.mp miss
  refine ⟨p,Finset.mem_range.mp hp,?_⟩
  intro r hr
  let key : ↥todo.toFinset := ⟨r,List.mem_toFinset.mpr hr⟩
  have inUsed : chosen key ∈ used := Finset.mem_image.mpr ⟨key,Finset.mem_attach _ _,rfl⟩
  have origin := Classical.choose_spec (origins key)
  exact ⟨chosen key,origin.1,fun h => absent (h ▸ inUsed),origin.2⟩

private def cut (n p v : Nat) : Bool :=
  if p+1 < n then decide (v ≤ p+1) else false

private theorem cut_edge {n p i : Nat} (hp : p < n) (hi : i < n) (away : i ≠ p) :
    (edge n i).eval (cut n p) = true := by
  rw [edge_eval]
  by_cases step : i+1 < n
  · simp only [step,ite_true,cut]
    by_cases omitted : p+1 < n
    · simp only [omitted,ite_true,decide_eq_decide]
      omega
    · simp [omitted]
  · have omitted : p+1 < n := by omega
    have start : 1 ≤ p+1 := by omega
    have finish : ¬ i+1 ≤ p+1 := by omega
    simp [step,cut,omitted,start,finish]

private def active (n p : Nat) (flip : Bool) (v : Nat) : Bool :=
  if v = 0 then true else if flip then !cut n p v else cut n p v

private theorem active_edge {n p i : Nat} (hp : p < n) (hi : i < n) (away : i ≠ p) (flip : Bool) :
    (guardedRows n i).eval (active n p flip) = true := by
  rw [guarded_on (by simp [active]),edge_eval]
  have raw := (edge_eval n i (cut n p)).mp (cut_edge hp hi away)
  by_cases h : i+1 < n <;> cases flip <;>
    simpa [h,active,show i+1 ≠ 0 by omega,show i+2 ≠ 0 by omega] using raw

private def inactive (u w : Nat) (p q : Bool) (v : Nat) : Bool :=
  if v = u then !p else if v = w then !q else false

theorem small_not_closed {n : Nat} (enough : 3 ≤ n) {todo : CNF Nat}
    (sub : todo ⊆ cycle n) (nonempty : todo ≠ []) (short : todo.length < n) :
    ¬BoundaryStates.MajorityClosed (fun a => todo.eval a = true) := by
  obtain ⟨missing,below,origins⟩ := missingEdge sub short
  have model (flip : Bool) : todo.eval (active n missing flip) = true := by
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro r used
    obtain ⟨i,hi,other,h⟩ := origins r used
    exact (CNF.eval_eq_true_iff _ _).mp (active_edge below hi other flip) r h
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil todo nonempty
  obtain ⟨u,w,p,q,form,un,wn,different⟩ := row_form enough (sub used)
  let z := inactive u w p q
  have off : z 0 = false := by simp [z,inactive,Ne.symm un,Ne.symm wn]
  have zModel : todo.eval z = true := (CNF.eval_eq_true_iff _ _).mpr fun r hr =>
    (CNF.eval_eq_true_iff _ _).mp (off_model n off) r (sub hr)
  let mid (v : Nat) := BoundaryStates.majority (active n missing false v) (active n missing true v) (z v)
  have on : mid 0 = true := by simp [mid,active,BoundaryStates.majority]
  have same (v : Nat) (no : v ≠ 0) : mid v = z v := by
    simp only [mid,active,ite_eq_right no,Bool.false_eq_true,ite_false,ite_true]
    cases cut n missing v <;> cases z v <;> rfl
  intro closed
  have bad := (CNF.eval_eq_true_iff _ _).mp (closed _ _ _ (model false) (model true) zModel) r used
  change Clause.eval mid r = true at bad
  rw [form] at bad
  have vu : mid u = !p := by rw [same u un]; simp [z,inactive]
  have vw : mid w = !q := by rw [same w wn]; simp [z,inactive,Ne.symm different]
  cases p <;> cases q <;> simp [Clause.eval_cons,Literal.eval,on,vu,vw] at bad

theorem small_no_binary {n : Nat} (enough : 3 ≤ n) {todo : CNF Nat}
    (sub : todo ⊆ cycle n) (nonempty : todo ≠ []) (short : todo.length < n) :
    ¬∃ b : CNF Nat, LocalBinary.Binary b ∧ ∀ a,
      GuardedCoreProjection.Projects b todo.vars a ↔ todo.eval a = true := by
  intro found
  exact small_not_closed enough sub nonempty short ((SemanticBinary.exact_binary_iff _).mp found)

/-- The unguarded cycle has equalities on its path and one closing disequality. -/
def bare (n : Nat) : CNF Nat := (List.range n).flatMap (edge n)

theorem bare_length (n : Nat) : (bare n).length = 2*n := by
  have counts : (fun i => (edge n i).length) = fun _ => 2 := by
    funext i
    unfold edge
    split <;> rfl
  simp [bare,List.length_flatMap,counts,Nat.mul_comm]

private theorem cycle_eq_map (n : Nat) : cycle n = (bare n).map (fun r => (0,false)::r) := by
  rw [cycle,bare,List.map_flatMap]
  rfl

theorem bare_row {n : Nat} (enough : 3 ≤ n) {r : Clause Nat} (used : r ∈ bare n) :
    ∃ u w p q, r = [(u,p),(w,q)] ∧ u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w := by
  have guarded : (0,false)::r ∈ cycle n := by
    rw [cycle_eq_map]
    exact List.mem_map_of_mem used
  obtain ⟨u,w,p,q,form,un,wn,different⟩ := row_form enough guarded
  exact ⟨u,w,p,q,(List.cons.inj form).2,un,wn,different⟩

theorem bare_unsat {n : Nat} (enough : 3 ≤ n) : ¬ (bare n).Satisfiable := by
  rintro ⟨a,sat⟩
  let b (v : Nat) := if v = 0 then true else a v
  have guarded : (cycle n).eval b = true := by
    rw [cycle_eq_map]
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    obtain ⟨u,w,p,q,rfl,un,wn,_⟩ := bare_row enough hc
    have yes := (CNF.eval_eq_true_iff ..).mp sat _ hc
    simpa [Clause.eval_cons,b,un,wn] using yes
  have no := (full_summary enough b).mp guarded
  simp [b] at no

theorem bare_small_pinned {n v : Nat} (positive : v ≠ 0) (bit : Bool)
    {todo : CNF Nat} (subset : todo ⊆ bare n) (short : todo.length < n) :
    ∃ a, a v = bit ∧ todo.eval a = true := by
  let tagged : CNF Nat := todo.map (fun r => (0,false)::r)
  have sub : tagged ⊆ cycle n := by
    intro r hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    rw [cycle_eq_map]
    exact List.mem_map_of_mem (subset hc)
  obtain ⟨p,hp,missing⟩ := missingEdge sub (by simpa [tagged] using short)
  let flip := cut n p v != bit
  let a := active n p flip
  refine ⟨a,?_,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  · cases h : cut n p v <;> cases bit <;> simp [a,active,positive,flip,h]
  · intro r hr
    have taggedRow : (0,false)::r ∈ tagged := List.mem_map_of_mem hr
    obtain ⟨i,hi,away,used⟩ := missing _ taggedRow
    have good := (CNF.eval_eq_true_iff ..).mp (active_edge hp hi away flip) _ used
    simpa [a,Clause.eval_cons,active] using good

end CanonicalResidual.GuardCycle

#print axioms CanonicalResidual.GuardCycle.full_summary
#print axioms CanonicalResidual.GuardCycle.small_no_binary
#print axioms CanonicalResidual.GuardCycle.bare_small_pinned
