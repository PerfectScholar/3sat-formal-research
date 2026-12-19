import ResidualMonotoneSelectorAffineCollectivePeel

/-! A family where an arbitrarily large number of surviving clauses is
necessary, but a single conditioned propagation pass suffices. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open AffineClauseLearning (pin)
open AffineClauseVolume (pin_holds opposite)

set_option maxRecDepth 8500
set_option maxHeartbeats 2700000

def chainRow : Nat → Clause Nat
  | 0 => [(1,true)]
  | i+1 => [(i+1,false),(i+2,true)]

def chain (n : Nat) : CNF Nat := (List.range (n+1)).map chainRow

def endpoint (n : Nat) : Clause Nat := [(n+1,true)]

private def cutoff (k v : Nat) : Bool := decide (v ≤ k)

private theorem cutoff_eval (k i : Nat) : (chainRow i).eval (cutoff k) = true ↔ i ≠ k := by
  cases i <;> simp only [chainRow,cutoff,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Bool.or_eq_true,Literal.eval_eq_true_iff,decide_eq_true_eq,decide_eq_false_iff_not]
  all_goals omega

theorem chain_all_rows_needed {n : Nat} {g : CNF Nat} (sub : g ⊆ chain n)
    (implies : ∀ a : Assignment,g.eval a = true → (endpoint n).eval a = true) : chain n ⊆ g := by
  intro row found
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp found
  by_contra missing
  have below := List.mem_range.mp hi
  have fit : g.eval (cutoff i) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (sub used)
    exact (cutoff_eval i j).mpr (fun eq => missing (eq ▸ used))
  have terminal := implies (cutoff i) fit
  simp only [endpoint,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff,
    cutoff,decide_eq_true_eq] at terminal
  omega

theorem chain_context_lower_bound {n : Nat} {g : CNF Nat} (sub : g ⊆ chain n)
    (implies : ∀ a : Assignment,g.eval a = true → (endpoint n).eval a = true) :
    n+1 ≤ g.length := by
  have distinct : Function.Injective chainRow := by
    intro i j same
    by_contra unequal
    have yes := (cutoff_eval i j).mpr (Ne.symm unequal)
    rw [← same] at yes
    exact (cutoff_eval i i).mp yes rfl
  have unique : (chain n).Nodup := (List.nodup_map_iff distinct).mpr List.nodup_range
  simpa [chain] using unique.length_le_of_subset (chain_all_rows_needed sub implies)

private theorem row_mem {i n : Nat} (less : i ≤ n) : chainRow i ∈ chain n :=
  List.mem_map_of_mem (List.mem_range.mpr (Nat.lt_succ_of_le less))

private theorem old_board {q : Closed} {a : Assignment} (now : (AffineUnitPropagation.step q).1.Holds a) :
    q.1.Holds a := fun e he => now e (List.mem_append_right _ he)

private theorem newly_removed {q : Closed} {a : Assignment} {r : Clause Nat}
    (model : (AffineUnitPropagation.step q).1.Holds a)
    (old : r ∈ q.2) (gone : r ∉ (AffineUnitPropagation.step q).2) : r.eval a = true := by
  have ready : AffineUnitPropagation.ready (q.1,r) = true := by
    cases ready : AffineUnitPropagation.ready (q.1,r) with
    | true => rfl
    | false => exact (gone (List.mem_filter.mpr ⟨old,by simp [ready]⟩)).elim
  have e : AffineCollectiveFusion.asEquation (AffineCollectiveFusion.active (q.1,r)) ∈
      AffineUnitPropagation.extracted q := List.mem_map_of_mem (List.mem_filter.mpr ⟨old,ready⟩)
  have bit := model _ (List.mem_append_left _ e)
  exact (AffineCollectiveFusion.active_exact (old_board model)).symm ▸
    (AffineCollectiveFusion.asEquation_exact (decide_eq_true_eq.mp ready)).mp bit

private theorem round_board (q : Closed) (i : Nat) {a : Assignment}
    (model : ((AffineUnitPropagation.step)^[i] q).1.Holds a) : q.1.Holds a := by
  induction i with
  | zero => exact model
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at model
    exact ih (old_board model)

private theorem round_removed (q : Closed) (i : Nat) {a : Assignment} {r : Clause Nat}
    (model : ((AffineUnitPropagation.step)^[i] q).1.Holds a) (old : r ∈ q.2)
    (gone : r ∉ ((AffineUnitPropagation.step)^[i] q).2) : r.eval a = true := by
  induction i with
  | zero => exact (gone old).elim
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at model gone
    by_cases still : r ∈ ((AffineUnitPropagation.step)^[i] q).2
    · exact newly_removed model still gone
    · exact ih (old_board model) still

theorem normalized_enforces_ready {q : Closed} {r : Clause Nat} (old : r ∈ q.2)
    (ready : AffineUnitPropagation.ready ((AffineUnitPropagation.normalize q).1,r) = true)
    {a : Assignment} (model : (AffineUnitPropagation.normalize q).1.Holds a) : r.eval a = true := by
  have gone : r ∉ (AffineUnitPropagation.normalize q).2 := by
    intro used
    rw [← AffineUnitPropagation.normalize_fixed q] at used
    have kept := (List.mem_filter.mp used).2
    simp [ready] at kept
  exact round_removed q q.2.length model old gone

theorem chain_value_in_normalized_board {n : Nat} {q : Closed} (present : chain n ⊆ q.2)
    {a : Assignment} (model : (AffineUnitPropagation.normalize q).1.Holds a) :
    a (n+1) = true := by
  let f := (AffineUnitPropagation.normalize q).1
  have all (i : Nat) (hi : i ≤ n) : ∀ x : Assignment, f.Holds x → x (i+1) = true := by
    induction i with
    | zero =>
      intro x eqns
      have old := present (row_mem (Nat.zero_le n))
      have short : AffineUnitPropagation.ready (f,chainRow 0) = true := by
        apply decide_eq_true
        exact (List.length_filter_le ..).trans (by simp [chainRow])
      have hold := normalized_enforces_ready old short eqns
      simpa [chainRow,Literal.eval_eq_true_iff] using hold
    | succ i ih =>
      intro x eqns
      have low := Nat.le_of_succ_le hi
      have old := present (row_mem hi)
      have killed : AffineWidthTwo.implies (f,pin (opposite (i+1,false))) = true := by
        exact (AffineWidthTwo.implies_exact ..).mpr fun y base =>
          (pin_holds ..).mpr (ih low y base)
      have short : AffineUnitPropagation.ready (f,chainRow (i+1)) = true := by
        apply decide_eq_true
        change (([(i+1,false),(i+2,true)] : Clause Nat).filter
          (fun l => !AffineWidthTwo.implies (f,pin (opposite l)))).length ≤ 1
        simp only [List.filter_cons,killed,Bool.not_true,Bool.false_eq_true,ite_false]
        split <;> simp
      have hold := normalized_enforces_ready old short eqns
      have value := ih low x eqns
      simpa [chainRow,Literal.eval_eq_true_iff,value] using hold
  exact all n le_rfl a model

theorem chain_conditioned_closes (n : Nat) :
    ¬ XORSAT.Satisfiable (conditioned ([],chain n) (endpoint n)).1 := by
  rintro ⟨a,ha⟩
  let q := restrict ([],chain n) (endpoint n)
  have base : q.1.Holds a := round_board q q.2.length ha
  -- A singleton denial is already present in the original affine board.
  have no : a (n+1) = false := by
    have unit : pin (opposite (n+1,true)) ∈ q.1 := by simp [q,restrict,endpoint,AffineClauseVolume.deny]
    exact (pin_holds ..).mp (base _ unit)
  have yes := chain_value_in_normalized_board (q := q) (n := n) (fun _ x => x) ha
  exact Bool.false_ne_true (no.symm.trans yes)

theorem chain_through (n : Nat) :
    through ([],chain n) [endpoint n] (endpoint n) = true := by
  suffices blocked (conditioned ([],chain n) (endpoint n)) (endpoint n) = true by
    simpa [through] using this
  rw [blocked,AffineUnitPropagation.refute,Bool.not_eq_true',Bool.eq_false_iff]
  intro alive
  obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp alive
  let q := restrict (conditioned ([],chain n) (endpoint n)) (endpoint n)
  have original := round_board q q.2.length model
  have before : (conditioned ([],chain n) (endpoint n)).1.Holds a :=
    fun e he => original e (List.mem_append_right _ he)
  exact chain_conditioned_closes n ⟨a,before⟩

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

