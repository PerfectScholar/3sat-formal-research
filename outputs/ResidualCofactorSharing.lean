import ResidualCofactorSchedule

/-! Compare shared code, reusable residual functions, and calls on a single supplied assignment. -/
namespace CanonicalResidual.PhaseJoin.Cofactor

open Cslib.Logic.PL

private def pairRows (i : Nat) : CNF Nat :=
  [[(2*i,false),(2*i+1,true)],[(2*i,true),(2*i+1,false)]]

def equalPairs (n : Nat) : CNF Nat := (List.range n).flatMap pairRows

def schedule (n : Nat) : List Nat := (List.range n).map (2*·)

theorem equalPair_count (n : Nat) : (equalPairs n).length = 2*n := by
  have count (is : List Nat) : (is.flatMap pairRows).length = 2*is.length := by
    induction is with
    | nil => rfl
    | cons i rest ih =>
      simp [pairRows,ih,Nat.mul_add,Nat.add_comm]
      omega
  simpa [equalPairs] using count (List.range n)

theorem equalPair_width {n : Nat} {r : Clause Nat} (used : r ∈ equalPairs n) : r.length = 2 := by
  obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp used
  simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl <;> rfl

private theorem pair_eval (i : Nat) (a : Assignment) :
    (pairRows i).eval a = true ↔ a (2*i) = a (2*i+1) := by
  cases h₁ : a (2*i) <;> cases h₂ : a (2*i+1) <;> simp [pairRows,CNF.eval,Clause.eval,Literal.eval,h₁,h₂]

theorem equalPair_eval (n : Nat) (a : Assignment) :
    (equalPairs n).eval a = true ↔ ∀ i < n, a (2*i) = a (2*i+1) := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all i small
    apply (pair_eval i a).mp
    exact (CNF.eval_eq_true_iff ..).mpr fun r hit => all r (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,hit⟩)
  · intro all r seen
    obtain ⟨i,inside,pair⟩ := List.mem_flatMap.mp seen
    exact (CNF.eval_eq_true_iff ..).mp ((pair_eval i a).mpr (all i (List.mem_range.mp inside))) r pair

theorem even_written {i n : Nat} (h : i < n) : 2*i ∈ schedule n :=
  List.mem_map_of_mem (List.mem_range.mpr h)

theorem odd_unwritten (i n : Nat) : 2*i+1 ∉ schedule n := by
  intro hit
  obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
  omega

private theorem schedule_nodup (n : Nat) : (schedule n).Nodup := by
  apply List.Nodup.map (l := List.range n) (f := (2*·)) (fun a b eq => by
    change 2*a = 2*b at eq
    omega)
  exact List.nodup_range

theorem all_contexts_called (n : Nat) : (run (equalPairs n).eval (schedule n) (fun _ => false)).2 = 2^n := by
  have count := run_last_calls (f := (equalPairs n).eval) (a := fun _ => false) (schedule_nodup n) (by
    intro a fixed
    rw [equalPair_eval]
    constructor
    · intro matched w hw
      obtain ⟨i,inside,rfl⟩ := List.mem_map.mp hw
      exact (matched i (List.mem_range.mp inside)).trans (fixed _ (odd_unwritten i n))
    · intro zero i small
      exact (zero _ (even_written small)).trans (fixed _ (odd_unwritten i n)).symm)
  simpa [schedule] using count

def separateCalls (n : Nat) : Nat :=
  ((List.range n).map fun i => (run (pairRows i).eval [2*i] (fun _ => false)).2).sum

theorem separate_calls (n : Nat) : separateCalls n = 2*n := by
  have per (i : Nat) : (run (pairRows i).eval [2*i] (fun _ => false)).2 = 2 := by
    let a : Assignment := fun _ => false
    have fail : (pairRows i).eval (Function.update a (2*i) true) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have different := (pair_eval ..).mp h
      simp [a] at different
    have pass : (pairRows i).eval (Function.update a (2*i) false) = true := by
      apply (pair_eval ..).mpr
      simp [a]
    change (run (pairRows i).eval [2*i] a).2 = 2
    simp [run,fail,pass]
  have total (ids : List Nat) : (ids.map fun i => (run (pairRows i).eval [2*i] (fun _ => false)).2).sum = 2*ids.length := by
    simp_rw [per]
    induction ids with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]
      omega
  simpa [separateCalls] using total (List.range n)

theorem closed_projection (n : Nat) (a : Assignment) : project (equalPairs n).eval (schedule n) a = true := by
  apply (project_exact ..).mpr
  let lifted (w : Nat) := if w ∈ schedule n then a (w+1) else a w
  refine ⟨lifted,fun w off => by simp [lifted,off],(equalPair_eval ..).mpr ?_⟩
  intro i small
  simp [lifted,even_written small,odd_unwritten]

private def pairAssign {n : Nat} (x y : Fin n → Bool) (v : Nat) : Bool :=
  if h : v/2 < n then if v%2 = 0 then x ⟨v/2,h⟩ else y ⟨v/2,h⟩ else false

private theorem pairAssign_even {n : Nat} (x y : Fin n → Bool) (i : Fin n) : pairAssign x y (2*i.val) = x i := by
  have div : 2*i.val/2 = i.val := by omega
  have mod : 2*i.val%2 = 0 := by omega
  simp [pairAssign,div,mod,i.isLt]

private theorem pairAssign_odd {n : Nat} (x y : Fin n → Bool) (i : Fin n) : pairAssign x y (2*i.val+1) = y i := by
  have div : (2*i.val+1)/2 = i.val := by omega
  have mod : (2*i.val+1)%2 = 1 := by omega
  simp [pairAssign,div,mod,i.isLt]

def contextFunction {n : Nat} (x : Fin n → Bool) (y : Fin n → Bool) : Bool := (equalPairs n).eval (pairAssign x y)

theorem context_eval {n : Nat} (x y : Fin n → Bool) : contextFunction x y = true ↔ x = y := by
  rw [contextFunction,equalPair_eval]
  constructor
  · intro same
    funext i
    simpa only [pairAssign_even,pairAssign_odd] using same i.val i.isLt
  · intro eq i small
    rw [pairAssign_even x y ⟨i,small⟩,pairAssign_odd x y ⟨i,small⟩,eq]

theorem semantic_key_count {n : Nat} {ι : Type} [Fintype ι] (key : (Fin n → Bool) → ι)
    (sound : ∀ x y, key x = key y → contextFunction x = contextFunction y) : 2^n ≤ Fintype.card ι := by
  have different : Function.Injective key := by
    intro x y eq
    have same := congrFun (sound x y eq) y
    exact (context_eval x y).mp (same.trans ((context_eval y y).mpr rfl))
  simpa using Fintype.card_le_of_injective key different

end CanonicalResidual.PhaseJoin.Cofactor

#print axioms CanonicalResidual.PhaseJoin.Cofactor.all_contexts_called
#print axioms CanonicalResidual.PhaseJoin.Cofactor.separate_calls
#print axioms CanonicalResidual.PhaseJoin.Cofactor.closed_projection
#print axioms CanonicalResidual.PhaseJoin.Cofactor.semantic_key_count
