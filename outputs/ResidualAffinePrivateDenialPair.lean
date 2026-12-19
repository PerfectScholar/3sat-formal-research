import ResidualAffineDenialHullFeedbackRun
import ResidualAffinePhaseMaskDenialSpan
import ResidualAffineReadoutSeparation

/-! Eliminating a private Boolean coordinate from two affine denials
creates a single affine denial on the remaining coordinates. -/
namespace CanonicalResidual.AffinePrivateDenialPair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn Equations Board canonical)
open AffineRelativeBasis (holds_append)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open scoped List

set_option maxRecDepth 21000
set_option maxHeartbeats 4000000

def pivot (v : Nat) (d : Equations) : Option Eqn := d.find? (fun e => e.vars.contains v)

def hit (v : Nat) (d : Equations) : Bool := (pivot v d).isSome

theorem pivot_spec {v : Nat} {d : Equations} {p : Eqn} (found : pivot v d = some p) :
    p ∈ d ∧ v ∈ p.vars :=
  ⟨List.mem_of_find?_eq_some found,List.contains_iff_mem.mp (List.find?_some (p := fun e : Eqn => e.vars.contains v) found)⟩

theorem miss_free {v : Nat} {d : Equations} (miss : hit v d = false) :
    ∀ r ∈ d,v ∉ r.vars := by
  intro r used there
  cases known : pivot v d with
  | none =>
    exact ((List.find?_eq_none.mp known) r used) (List.contains_iff_mem.mpr there)
  | some p => simp [hit,known] at miss

theorem row_update {v : Nat} {r : Eqn} (free : v ∉ r.vars) (a : Nat → Bool) (b : Bool) :
    r.Holds (Function.update a v b) ↔ r.Holds a := by
  unfold AffineEquation.Holds
  rw [List.map_congr_left (g := a)]
  intro x hx
  have ne : x ≠ v := by intro eq; subst x; exact free hx
  exact Function.update_of_ne ne b a

theorem system_update {v : Nat} {d : Equations} (free : ∀ r ∈ d,v ∉ r.vars)
    (a : Nat → Bool) (b : Bool) : d.Holds (Function.update a v b) ↔ d.Holds a :=
  forall_congr' fun r => forall_congr' fun used => row_update (free r used) a b

private theorem value_update {p : Eqn} {v : Nat} (distinct : p.vars.Nodup)
    (present : v ∈ p.vars) (a : Nat → Bool) (b : Bool) :
    DenialRank.value p (Function.update a v b) =
      DenialRank.value p (Function.update a v false) + b := by
  obtain ⟨left,right,shape,awayLeft⟩ := List.eq_append_cons_of_mem present
  have nd : (left ++ v :: right).Nodup := shape ▸ distinct
  have awayRight : v ∉ right := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have same (xs : List Nat) (away : v ∉ xs) (t : Bool) :
      xs.map (Function.update a v t) = xs.map a := by
    apply List.map_congr_left
    intro x hx
    have ne : x ≠ v := by intro eq; subst x; exact away hx
    exact Function.update_of_ne ne t a
  simp only [DenialRank.value,shape,List.map_append,List.map_cons,List.sum_append,
    List.sum_cons,Function.update_self,same left awayLeft,same right awayRight]
  cases (left.map a).sum <;> cases (right.map a).sum <;> cases p.rhs <;> cases b <;> rfl

def forbidden (v : Nat) (a : Nat → Bool) (p : Eqn) : Bool :=
  DenialRank.value p (Function.update a v false)

theorem pivot_value {p : Eqn} {v : Nat} (distinct : p.vars.Nodup) (present : v ∈ p.vars)
    (a : Nat → Bool) (b : Bool) : p.Holds (Function.update a v b) ↔ b = forbidden v a p := by
  rw [← DenialRank.value_zero,value_update distinct present a b]
  unfold forbidden
  cases DenialRank.value p (Function.update a v false) <;> cases b <;> decide

theorem fibre {ns : List Nat} {d : Equations} {v : Nat} {p : Eqn} (names : ns.Nodup)
    (inside : Board ns d) (lookup : pivot v d = some p) (a : Nat → Bool) (b : Bool) :
    d.Holds (Function.update a v b) ↔ (AffineRows.step ns v d).Holds a ∧ b = forbidden v a p := by
  obtain ⟨pMem,pUses⟩ := pivot_spec lookup
  have unique := (inside p pMem).nodup names
  have same (b : Bool) := pivot_value unique pUses a b
  constructor
  · intro model
    exact ⟨(AffineRows.step_exact names inside v a).mpr ⟨b,model⟩,(same b).mp (model p pMem)⟩
  · rintro ⟨base,rfl⟩
    obtain ⟨choice,model⟩ := (AffineRows.step_exact names inside v a).mp base
    have equal := (same choice).mp (model p pMem)
    exact equal ▸ model

def clash (ns : List Nat) (p q : Eqn) : Eqn :=
  AffineWidthTwo.negate (canonical ns (DenialRank.xorRow p q))

theorem clash_scope (ns : List Nat) (p q : Eqn) : (clash ns p q).vars <+ ns :=
  List.filter_sublist

private theorem clash_absent {ns : List Nat} {p q : Eqn} {v : Nat}
    (pnd : p.vars.Nodup) (qnd : q.vars.Nodup) (pv : v ∈ p.vars) (qv : v ∈ q.vars) :
    v ∉ (clash ns p q).vars := by
  intro used
  have odd : XORSAT.coefficient (p.vars ++ q.vars) v = true := (List.mem_filter.mp used).2
  have plus : XORSAT.coefficient (p.vars ++ q.vars) v =
      XORSAT.coefficient p.vars v + XORSAT.coefficient q.vars v := by
    simp only [XORSAT.coefficient,List.map_append,List.sum_append]
  rw [plus,AffineRows.coefficient_mem _ pnd,AffineRows.coefficient_mem _ qnd,
    List.contains_iff_mem.mpr pv,List.contains_iff_mem.mpr qv] at odd
  cases odd

theorem clash_exact {ns : List Nat} {p q : Eqn} {v : Nat}
    (names : ns.Nodup) (pSub : p.vars <+ ns) (qSub : q.vars <+ ns)
    (pv : v ∈ p.vars) (qv : v ∈ q.vars) (a : Nat → Bool) :
    (clash ns p q).Holds a ↔ forbidden v a p ≠ forbidden v a q := by
  have absent := clash_absent (ns := ns) (pSub.nodup names) (qSub.nodup names) pv qv
  rw [← row_update absent a false,clash,AffineWidthTwo.negate_exact]
  have inside : (DenialRank.xorRow p q).vars ⊆ ns :=
    fun _ used => (List.mem_append.mp used).elim (fun h => pSub.subset h) (fun h => qSub.subset h)
  rw [AffineRows.canonical_eval _ names inside,← DenialRank.value_zero,DenialRank.value_xor]
  unfold forbidden
  cases DenialRank.value p (Function.update a v false) <;>
    cases DenialRank.value q (Function.update a v false) <;> decide

def merge (ns : List Nat) (v : Nat) (d e : Equations) (p q : Eqn) : Equations :=
  clash ns p q :: (AffineRows.step ns v d ++ AffineRows.step ns v e)

theorem merge_exact {ns : List Nat} {v : Nat} {d e : Equations} {p q : Eqn}
    (names : ns.Nodup) (dScope : Board ns d) (eScope : Board ns e)
    (dp : pivot v d = some p) (ep : pivot v e = some q) (a : Nat → Bool) :
    ¬ (merge ns v d e p q).Holds a ↔
      ∃ b : Bool, ¬ d.Holds (Function.update a v b) ∧ ¬ e.Holds (Function.update a v b) := by
  obtain ⟨hd,pv⟩ := pivot_spec dp
  obtain ⟨he,qv⟩ := pivot_spec ep
  unfold merge
  rw [PairHalf.holds_cons,holds_append,clash_exact names (dScope p hd) (eScope q he) pv qv a]
  simp only [fibre names dScope dp a,fibre names eScope ep a]
  cases h : forbidden v a p <;> cases k : forbidden v a q <;> simp [Bool.exists_bool] <;> tauto

theorem merge_board {ns : List Nat} {v : Nat} {d e : Equations} {p q : Eqn}
    (dScope : Board ns d) (eScope : Board ns e) :
    Board ns (merge ns v d e p q) := by
  intro r used
  rcases List.mem_cons.mp used with rfl | other
  · exact clash_scope .. 
  · exact (List.mem_append.mp other).elim (AffineRows.step_board v dScope r) (AffineRows.step_board v eScope r)

theorem step_strict {ns : List Nat} {d : Equations} {v : Nat} {p : Eqn}
    (lookup : pivot v d = some p) : (AffineRows.step ns v d).length < d.length := by
  obtain ⟨used,pv⟩ := pivot_spec lookup
  have cleared : AffineRows.clear ns v p p = ⟨[],false⟩ := by
    unfold AffineRows.clear
    rw [ite_eq_left (List.contains_iff_mem.mpr pv)]
    unfold AffineRows.plus
    have zeros (x : Nat) : (XORSAT.coefficient p.vars x + XORSAT.coefficient p.vars x) = false := by
      cases XORSAT.coefficient p.vars x <;> rfl
    simp only [zeros,List.filter_false]
    cases p.rhs <;> rfl
  let rows := d.map (AffineRows.clear ns v p)
  have no : ¬ AffineRows.nontrivial (AffineRows.clear ns v p p) = true := by simp [cleared,AffineRows.nontrivial]
  have lt : (rows.filter AffineRows.nontrivial).length < rows.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,List.mem_map_of_mem used,no⟩
  unfold AffineRows.step
  rw [show List.find? (fun e => e.vars.contains v) d = some p from lookup]
  change (AffineRows.trim rows).length < d.length
  have shrinks : (AffineRows.trim rows).length ≤ (rows.filter AffineRows.nontrivial).length :=
    (List.dedup_sublist _).length_le
  exact shrinks.trans_lt (by simpa [rows] using lt)

theorem merge_saves_row {ns : List Nat} {v : Nat} {d e : Equations} {p q : Eqn}
    (dp : pivot v d = some p) (ep : pivot v e = some q) :
    (merge ns v d e p q).length < d.length + e.length := by
  have left := step_strict (ns := ns) dp
  have right := step_strict (ns := ns) ep
  simp only [merge,List.length_cons,List.length_append]
  omega

theorem clash_as_plus (ns : List Nat) (p q : Eqn) :
    clash ns p q = AffineWidthTwo.negate (AffineRows.plus ns p q) := by
  have coefficient : XORSAT.coefficient (p.vars ++ q.vars) =
      fun v => XORSAT.coefficient p.vars v + XORSAT.coefficient q.vars v := by
    funext v
    simp only [XORSAT.coefficient,List.map_append,List.sum_append]
  unfold clash canonical DenialRank.xorRow AffineRows.plus
  dsimp only
  rw [coefficient]

#print axioms clash_as_plus
#print axioms pivot_spec
#print axioms miss_free
#print axioms system_update
#print axioms fibre
#print axioms clash_exact
#print axioms merge_exact
#print axioms merge_board
#print axioms step_strict
#print axioms merge_saves_row

end CanonicalResidual.AffinePrivateDenialPair
