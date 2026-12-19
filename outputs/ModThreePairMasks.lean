import ModThreeCoordinateMasks
import CslibFrontier.Computability.Complexity.Problems.TwoSAT

/-! Boolean free coordinates turn affine forms of support at most two into
ordinary two-literal clauses. Only their local truth tables are expanded. -/
namespace CanonicalResidual.ModThreeDense.PairMasks

open Cslib.Logic.PL
open CoordinateMasks (active value_active)

set_option maxHeartbeats 1450000
set_option maxRecDepth 15500

def bit (b : Bool) : F := if b then 1 else 0

def seed (n : Nat) (a : Nat → Bool) : List F := (List.range n).map (bit ∘ a)

def bits : List Bool := [false,true]
def pairs : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def available (r : Row) : Bool := Decidable.decide ((active r.coeffs 0).length ≤ 2)

def constantRows (r : Row) : CNF Nat := if -r.rhs == 2 then [[]] else []

def unaryRows (r : Row) (u : F × Nat) : CNF Nat :=
  (bits.filter fun d => u.1 * bit d - r.rhs == 2).map fun d => [(u.2,!d)]

def binaryRows (r : Row) (u v : F × Nat) : CNF Nat :=
  (pairs.filter fun d => u.1 * bit d.1 + v.1 * bit d.2 - r.rhs == 2).map
    fun d => [(u.2,!d.1),(v.2,!d.2)]

def rowsFor (r : Row) : CNF Nat :=
  match active r.coeffs 0 with
  | [] => constantRows r
  | [u] => unaryRows r u
  | [u,v] => binaryRows r u v
  | _ => []

def build (rows : System) : Option (CNF Nat) :=
  if rows.all available then some (rows.flatMap rowsFor) else none

theorem mem_bits : ∀ d,d ∈ bits := by decide +kernel
theorem mem_pairs : ∀ d,d ∈ pairs := by decide +kernel

theorem bit_at {n j : Nat} (a : Nat → Bool) (h : j < n) :
    (seed n a).getD j 0 = bit (a j) := by
  have fits : j < (seed n a).length := by simpa [seed] using h
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fits,Option.getD_some]
  simp [seed,List.getElem_range]

theorem active_lt {r : Row} {n : Nat} (width : r.coeffs.length = n)
    {u : F × Nat} (used : u ∈ active r.coeffs 0) : u.2 < n := by
  have got := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp used).1
  exact width ▸ (List.getElem?_eq_some_iff.mp got).1

private theorem eval_unit (a : Nat → Bool) (i : Nat) (b : Bool) :
    Clause.eval a [(i,!b)] = true ↔ a i ≠ b := by
  cases b <;> cases h : a i <;> simp [Clause.eval_cons,Literal.eval,h]

private theorem eval_pair (a : Nat → Bool) (i j : Nat) (b c : Bool) :
    Clause.eval a [(i,!b),(j,!c)] = true ↔ a i ≠ b ∨ a j ≠ c := by
  cases b <;> cases c <;> cases hb : a i <;> cases hc : a j <;>
    simp [Clause.eval_cons,Literal.eval,hb,hc]

theorem unary_eval (r : Row) (u : F × Nat) (a : Nat → Bool) :
    (unaryRows r u).eval a = true ↔ u.1 * bit (a u.2) - r.rhs ≠ 2 := by
  constructor
  · intro model bad
    have used : [(u.2,!(a u.2))] ∈ unaryRows r u := List.mem_map.mpr
      ⟨a u.2,List.mem_filter.mpr ⟨mem_bits _,beq_iff_eq.mpr bad⟩,rfl⟩
    exact (eval_unit a u.2 (a u.2)).mp ((CNF.eval_eq_true_iff ..).mp model _ used) rfl
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro clause used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
    apply (eval_unit a u.2 d).mpr
    intro eq
    apply good
    rw [eq]
    exact beq_iff_eq.mp (List.mem_filter.mp hd).2

theorem binary_eval (r : Row) (u v : F × Nat) (a : Nat → Bool) :
    (binaryRows r u v).eval a = true ↔ u.1 * bit (a u.2) + v.1 * bit (a v.2) - r.rhs ≠ 2 := by
  constructor
  · intro model bad
    let d := (a u.2,a v.2)
    have used : [(u.2,!d.1),(v.2,!d.2)] ∈ binaryRows r u v := List.mem_map.mpr
      ⟨d,List.mem_filter.mpr ⟨mem_pairs _,beq_iff_eq.mpr bad⟩,rfl⟩
    have keep := (eval_pair a u.2 v.2 d.1 d.2).mp ((CNF.eval_eq_true_iff ..).mp model _ used)
    exact keep.elim (fun h => h rfl) (fun h => h rfl)
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro clause used
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
    apply (eval_pair a u.2 v.2 d.1 d.2).mpr
    by_contra all
    push Not at all
    apply good
    rw [all.1,all.2]
    exact beq_iff_eq.mp (List.mem_filter.mp hd).2

theorem rowsFor_eval {r : Row} {n : Nat} (width : r.coeffs.length = n)
    (small : available r = true) (a : Nat → Bool) :
    (rowsFor r).eval a = true ↔ value r (seed n a) ≠ 2 := by
  have len : (active r.coeffs 0).length ≤ 2 := of_decide_eq_true small
  cases h : active r.coeffs 0 with
  | nil =>
    have base : value r (seed n a) = -r.rhs := by simp [value_active,h]
    by_cases clash : -r.rhs = 2
    · simp [rowsFor,h,base,constantRows,clash,CNF.eval_cons,Clause.eval_nil]
    · simp [rowsFor,h,base,constantRows,clash]
  | cons u xs =>
    cases xs with
    | nil =>
      have iu := active_lt width (u := u) (by simp [h])
      simpa only [rowsFor,h,value_active,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,bit_at a iu] using unary_eval r u a
    | cons v xs =>
      cases xs with
      | nil =>
        have iu := active_lt width (u := u) (by simp [h])
        have iv := active_lt width (u := v) (by simp [h])
        simpa only [rowsFor,h,value_active,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,bit_at a iu,bit_at a iv] using binary_eval r u v a
      | cons w rest =>
        simp [h] at len

theorem rowsFor_width (r : Row) : ∀ c ∈ rowsFor r,c.length ≤ 2 := by
  intro c mem
  unfold rowsFor at mem
  split at mem
  · unfold constantRows at mem
    split at mem <;> simp_all
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    simp
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    simp
  · simp at mem

theorem build_exists {rows : System} (small : ∀ r ∈ rows,available r = true) :
    ∃ f,build rows = some f := by
  refine ⟨rows.flatMap rowsFor,?_⟩
  simp [build,List.all_eq_true.mpr small]

theorem build_width {rows : System} {f : CNF Nat} (hit : build rows = some f) :
    ∀ c ∈ f,c.length ≤ 2 := by
  unfold build at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    intro c hc
    obtain ⟨r,_,inside⟩ := List.mem_flatMap.mp hc
    exact rowsFor_width r c inside
  · simp at hit

theorem build_eval {rows : System} {n : Nat} {f : CNF Nat} (width : Width n rows)
    (hit : build rows = some f) (a : Nat → Bool) :
    f.eval a = true ↔ ∀ r ∈ rows,value r (seed n a) ≠ 2 := by
  unfold build at hit
  split at hit
  · rename_i small
    obtain rfl := (Option.some.inj hit).symm
    rw [CNF.eval_flatMap_eq_true_iff]
    exact forall₂_congr fun r hr => rowsFor_eval (width r hr) (List.all_eq_true.mp small r hr) a
  · simp at hit


theorem rowsFor_count (r : Row) : (rowsFor r).length ≤ 4 := by
  unfold rowsFor
  split
  · unfold constantRows
    split <;> decide +revert
  · simp only [unaryRows,List.length_map]
    exact (List.length_filter_le ..).trans (by decide)
  · simp only [binaryRows,List.length_map]
    exact (List.length_filter_le ..).trans (by decide)
  · simp

theorem build_count {rows : System} {f : CNF Nat} (hit : build rows = some f) :
    f.length ≤ 4*rows.length := by
  have total (xs : System) : (xs.flatMap rowsFor).length ≤ 4*xs.length := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have one := rowsFor_count r
      omega
  unfold build at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    exact total rows
  · simp at hit


end CanonicalResidual.ModThreeDense.PairMasks

