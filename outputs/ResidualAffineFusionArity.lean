import ResidualAffineDenialFusion

/-! Exact union fusion may need all branches, even with a ternary affine board and binary clauses. -/
namespace CanonicalResidual.PhaseJoin.AffineFusionArity

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineClauseVolume (deny deny_exact)

def bit (i : Nat) : Nat := 2*i+2

def state (i : Nat) : Nat := 2*i+1

def row (i : Nat) : Eqn := ⟨[bit i,state i,state (i+1)],true⟩

def board (n : Nat) : Equations := ⟨[state 0],false⟩ :: ⟨[state n],true⟩ :: (List.range n).map row

def guard : Clause Nat := [(0,true)]

def memberClause (i : Nat) : Clause Nat := [(0,true),(bit i,true)]

def clauses (ids : List Nat) : CNF Nat := ids.map memberClause

def witness (j : Nat) : Assignment := fun v =>
  if v = 0 then false else if v % 2 = 1 then decide (j < v/2) else decide (v/2 ≠ j+1)

@[simp] theorem witness_guard (j : Nat) : witness j 0 = false := rfl

@[simp] theorem witness_bit (j i : Nat) : witness j (bit i) = decide (i ≠ j) := by
  have nz : bit i ≠ 0 := by unfold bit; omega
  have even : bit i % 2 ≠ 1 := by unfold bit; omega
  have half : bit i / 2 = i+1 := by unfold bit; omega
  simp [witness,nz,even,half]

@[simp] theorem witness_state (j i : Nat) : witness j (state i) = decide (j < i) := by
  have nz : state i ≠ 0 := by unfold state; omega
  have odd : state i % 2 = 1 := by unfold state; omega
  have half : state i / 2 = i := by unfold state; omega
  simp [witness,nz,odd,half]

theorem witness_holds {n j : Nat} (inside : j < n) : (board n).Holds (witness j) := by
  intro e he
  simp only [board,List.mem_cons,List.mem_map,List.mem_range] at he
  rcases he with rfl | rfl | ⟨i,_,rfl⟩
  · simp [AffineEquation.Holds,Bool.zero_eq_false]
  · simp [AffineEquation.Holds,inside,Bool.zero_eq_false]
  · rcases Nat.lt_trichotomy i j with before | same | after
    · have no : ¬ j < i := by omega
      have next : ¬ j < i+1 := by omega
      simp [row,AffineEquation.Holds,ne_of_lt before,no,next,Bool.add_eq_xor,Bool.zero_eq_false]
    · subst i
      simp [row,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
    · have next : j < i+1 := by omega
      simp [row,AffineEquation.Holds,ne_of_gt after,after,next,Bool.add_eq_xor,Bool.zero_eq_false]

theorem clauses_true (a : Assignment) (ids : List Nat) :
    (clauses ids).eval a = true ↔ ∀ i ∈ ids, a 0 = true ∨ a (bit i) = true := by
  simp [clauses,CNF.eval_eq_true_iff,memberClause,Clause.eval_cons,Literal.eval]

private theorem no_all_bits {n : Nat} {a : Assignment} (ha : (board n).Holds a)
    (all : ∀ i < n, a (bit i) = true) : False := by
  have lo : (⟨[state 0],false⟩ : Eqn).Holds a := ha _ List.mem_cons_self
  have hi : (⟨[state n],true⟩ : Eqn).Holds a := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have same (i : Nat) (hi : i < n) : a (state i) = a (state (i+1)) := by
    have member : row i ∈ board n :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hi)))
    have hr := ha _ member
    unfold row AffineEquation.Holds at hr
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,all i hi] at hr
    cases h₀ : a (state i) <;> cases h₁ : a (state (i+1)) <;>
      simp [h₀,h₁,Bool.add_eq_xor] at hr ⊢
  have init : a (state 0) = false := by simpa [AffineEquation.Holds] using lo
  have last : a (state n) = true := by simpa [AffineEquation.Holds] using hi
  have fixed : ∀ i ≤ n, a (state i) = false := by
    intro i
    induction i with
    | zero => exact fun _ => init
    | succ i ih =>
      intro cap
      exact (same i (by omega)).symm.trans (ih (by omega))
  exact Bool.noConfusion ((fixed n le_rfl).symm.trans last)

theorem global_fusion (n : Nat) {a : Assignment} (ha : (board n).Holds a) :
    guard.eval a = (clauses (List.range n)).eval a := by
  have guardTrue : guard.eval a = true ↔ a 0 = true := by simp [guard,Clause.eval_cons,Literal.eval]
  apply Bool.eq_iff_iff.mpr
  rw [guardTrue,clauses_true]
  constructor
  · exact fun h _ _ => Or.inl h
  · intro h
    by_contra notGuard
    exact no_all_bits ha (fun i hi => (h i (List.mem_range.mpr hi)).resolve_left notGuard)

theorem proper_cannot_be_affine {n : Nat} {ids : List Nat} (within : ids ⊆ List.range n)
    {i k j : Nat} (inI : i ∈ ids) (inK : k ∈ ids) (diff : i ≠ k)
    (outside : j ∉ ids) (hin : j < n) (target : Equations) :
    ¬ ∀ a : Assignment, (board n).Holds a → (target.Holds a ↔ (clauses ids).eval a = false) := by
  intro exactOnBoard
  have ki : k ≠ i := Ne.symm diff
  have ij : i ≠ j := fun eq => outside (eq ▸ inI)
  have kj : k ≠ j := fun eq => outside (eq ▸ inK)
  have wi := witness_holds (List.mem_range.mp (within inI))
  have wk := witness_holds (List.mem_range.mp (within inK))
  have wj := witness_holds hin
  let a : Assignment := fun v => witness i v + witness k v + witness j v
  have wa : (board n).Holds a := AffineWidthTwo.mix3 wi wk wj
  have reject {b : Assignment} {l : Nat} (inside : l ∈ ids) (off : b 0 = false)
      (one : b (bit l) = false) : (clauses ids).eval b = false := by
    apply Bool.eq_false_iff.mpr
    intro sat
    simpa [off,one] using (clauses_true _ _).mp sat l inside
  have badI := (exactOnBoard _ wi).mpr (reject inI (by simp) (by simp))
  have badK := (exactOnBoard _ wk).mpr (reject inK (by simp) (by simp))
  have badA := (exactOnBoard _ wa).mpr
    (reject inI (by simp [a,Bool.add_eq_xor]) (by simp [a,diff,ij,Bool.add_eq_xor]))
  have mixed := AffineWidthTwo.mix3 badI badK badA
  have cancel : (fun v => witness i v + witness k v + a v) = witness j := by
    funext v
    simp only [a]
    cases witness i v <;> cases witness k v <;> cases witness j v <;> decide
  rw [cancel] at mixed
  have sat : (clauses ids).eval (witness j) = true := (clauses_true _ _).mpr fun l hl =>
    Or.inr (by simp [show l ≠ j from fun eq => outside (eq ▸ hl)])
  exact Bool.noConfusion (((exactOnBoard _ wj).mp mixed).symm.trans sat)

theorem no_proper_fusion {n : Nat} {ids : List Nat} (within : ids ⊆ List.range n)
    (distinct : ids.Nodup) (two : 2 ≤ ids.length) (proper : ids.length < n) (t : Clause Nat) :
    ¬ ∀ a : Assignment, (board n).Holds a → t.eval a = (clauses ids).eval a := by
  have missing : ∃ j, j ∈ List.range n ∧ j ∉ ids := by
    by_contra lack
    have sub : List.range n ⊆ ids := by
      intro j hj
      by_contra hn
      exact lack ⟨j,hj,hn⟩
    have le := (List.nodup_range (n := n)).length_le_of_subset sub
    simp only [List.length_range] at le
    omega
  obtain ⟨j,inside,outside⟩ := missing
  have first : 0 < ids.length := by omega
  have second : 1 < ids.length := by omega
  have different : ids[0] ≠ ids[1] := by
    intro eq
    have eqIdx := distinct.getElem_inj_iff.mp eq
    omega
  intro exactOnBoard
  exact proper_cannot_be_affine within (List.getElem_mem first) (List.getElem_mem second) different outside
    (List.mem_range.mp inside) (deny t) (fun a ha => by rw [deny_exact,exactOnBoard a ha])

theorem narrow_board (n : Nat) : ∀ e ∈ board n, e.vars.length ≤ 3 := by
  intro e eh
  simp only [board,List.mem_cons,List.mem_map] at eh
  rcases eh with rfl | rfl | ⟨i,_,rfl⟩ <;> simp [row]

theorem no_uniform_arity (bound : Nat) : ∃ n > bound,
    (∀ e ∈ board n, e.vars.length ≤ 3) ∧ (∀ c ∈ clauses (List.range n), c.length = 2) ∧
    (∀ a : Assignment, (board n).Holds a → guard.eval a = (clauses (List.range n)).eval a) ∧
    ∀ ids : List Nat, ids ⊆ List.range n → ids.Nodup → 2 ≤ ids.length → ids.length ≤ bound →
      ∀ t : Clause Nat, ¬ ∀ a : Assignment, (board n).Holds a → t.eval a = (clauses ids).eval a := by
  refine ⟨bound+2,by omega,narrow_board _,?_,fun _ h => global_fusion _ h,?_⟩
  · intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    rfl
  · intro ids within distinct two small t
    exact no_proper_fusion within distinct two (by omega) t

end CanonicalResidual.PhaseJoin.AffineFusionArity

#print axioms CanonicalResidual.PhaseJoin.AffineFusionArity.no_uniform_arity
#print axioms CanonicalResidual.PhaseJoin.AffineFusionArity.proper_cannot_be_affine
