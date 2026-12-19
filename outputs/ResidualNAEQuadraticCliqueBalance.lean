import ResidualNAEQuadraticFixedCanonical

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance

open Iteration (Feasible)

set_option maxHeartbeats 2000000

def tails {α : Type} (xs : List α) : List (α × List α) :=
  xs.zipIdx.map (fun (x,i) => (x,xs.drop (i+1)))

private theorem tails_cons {α : Type} (x : α) (xs : List α) :
    tails (x::xs) = (x,xs)::tails xs := by
  simp only [tails,List.zipIdx_cons',List.map_cons,List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
  rfl

def pairs {α : Type} (xs : List α) : List (α × α) :=
  (tails xs).flatMap (fun (x,ys) => ys.map (x,·))

@[simp] theorem pairs_cons {α : Type} (x : α) (xs : List α) :
    pairs (x::xs) = xs.map (x,·) ++ pairs xs := by simp [pairs,tails_cons]

theorem pair_square {α : Type} (f : α → ℚ) (xs : List α) :
    2*(((pairs xs).map (fun p => f p.1*f p.2)).sum) + ((xs.map (fun x => (f x)^2)).sum) =
      ((xs.map f).sum)^2 := by
  have scale (r : ℚ) (ys : List α) :
      (ys.map (fun y => r*f y)).sum = r*(ys.map f).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons,ih,mul_add]
  induction xs with
  | nil => norm_num [pairs,tails]
  | cons x xs ih =>
    simp only [pairs_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons,scale]
    linear_combination ih

theorem edge_value (a : Nat → Bool) (u v : Nat) : product a (edge u v) =
    spin (a u)*spin (a v) := by
  unfold edge product
  split <;> simp [mul_comm]

def uniformRow (w : Int) (p : Nat × Nat) : Coupling :=
  (edge p.1 p.2,w)

def uniform (xs : List Nat) (w : Int) : List Coupling := (pairs xs).map (uniformRow w)

def tally (a : Nat → Bool) (xs : List Nat) : ℚ := (xs.map (spin ∘ a)).sum

theorem uniform_square (a : Nat → Bool) (xs : List Nat) (w : Int) :
    2*energyCost a (uniform xs w) = (w : ℚ)*((tally a xs)^2-xs.length) := by
  have diagonal : (xs.map (fun x => ((spin ∘ a) x)^2)).sum = xs.length := by
    have units (x : Nat) : (spin (a x))^2 = 1 := by rw [pow_two,spin_sq]
    simp [units]
  have fact := pair_square (spin ∘ a) xs
  rw [diagonal] at fact
  simp only [Function.comp_apply] at fact
  have scale (ps : List (Nat × Nat)) :
      energyCost a (ps.map (uniformRow w)) =
        (w : ℚ)*(ps.map (fun p => spin (a p.1)*spin (a p.2))).sum := by
    induction ps with
    | nil => simp [energyCost]
    | cons p ps ih =>
      change couplingCost a (uniformRow w p) + energyCost a (ps.map (uniformRow w)) = _
      rw [ih]
      simp [couplingCost,uniformRow,edge_value,mul_add]
  rw [uniform,scale,tally]
  linear_combination (w : ℚ)*fact

theorem tally_count (a : Nat → Bool) (xs : List Nat) :
    tally a xs = ((2*(xs.countP a) : Int) - (xs.length : Int) : Int) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    change spin (a x) + tally a xs = _
    rw [ih]
    cases hx : a x <;> simp [hx,spin] <;> ring

private theorem parity_square_floor (a : Nat → Bool) (xs : List Nat) :
    ((xs.length % 2 : Nat) : ℚ) ≤ (tally a xs)^2 := by
  let n := xs.length
  let z : Int := 2*(xs.countP a) - n
  have read : tally a xs = (z : ℚ) := tally_count a xs
  rw [read]
  change ((n%2 : Nat) : ℚ) ≤ (z : ℚ)^2
  by_cases h : n%2 = 0
  · rw [h,Nat.cast_zero]
    positivity
  · have one : n%2 = 1 := by omega
    have apart : z ≠ 0 := by dsimp [z]; omega
    rw [one,Nat.cast_one]
    by_cases sign : 0 ≤ z
    · have big : (1 : ℚ) ≤ z := by exact_mod_cast (show (1 : Int) ≤ z by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr big)]
    · have small : (z : ℚ) ≤ -1 := by exact_mod_cast (show z ≤ (-1 : Int) by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr small)]

private theorem balanced_tally (xs : List Nat) (h : xs.Nodup) :
    ∃ a : Nat → Bool, (tally a xs)^2 = ((xs.length%2 : Nat) : ℚ) := by
  let k := xs.length/2
  let first := xs.take k
  let second := xs.drop k
  let a : Nat → Bool := first.contains
  have split : first ++ second = xs := List.take_append_drop ..
  have disjoint : first.Disjoint second := (List.nodup_append'.mp (split.symm ▸ h)).2.2
  have keep : first.filter a = first :=
    List.filter_eq_self.mpr (fun v hv => List.contains_iff_mem.mpr hv)
  have hide : second.filter a = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv accepted
    exact List.disjoint_left.mp disjoint (List.contains_iff_mem.mp accepted) hv
  have members : xs.filter a = first := by
    calc
      xs.filter a = (first++second).filter a := congrArg (List.filter a) split.symm
      _ = first := by rw [List.filter_append,keep,hide,List.append_nil]
  have chosen : xs.countP a = k := by
    rw [List.countP_eq_length_filter,members,List.length_take]
    exact Nat.min_eq_left (Nat.div_le_self ..)
  refine ⟨a,?_⟩
  rw [tally_count,chosen]
  have signed : (2*(k : Int) - (xs.length : Int)) = -((xs.length%2 : Nat) : Int) := by
    dsimp [k]
    omega
  rw [signed]
  have values : xs.length%2 = 0 ∨ xs.length%2 = 1 := by omega
  rcases values with even | odd
  · norm_num [even]
  · norm_num [odd]

def minimum (w : Int) (n : Nat) : Int := -(w*(n/2 : Nat))

theorem uniform_feasible (xs : List Nat) (distinct : xs.Nodup) (w target : Int) (positive : 0 ≤ w) :
    Feasible (target,uniform xs w) ↔ minimum w xs.length ≤ target := by
  have comparison : (2 : ℚ)*((minimum w xs.length : Int) : ℚ) =
      (w : ℚ)*((↑(xs.length%2) : ℚ) - (xs.length : ℚ)) := by
    have nEq : (2 : ℚ)*(↑(xs.length/2) : ℚ) = (xs.length : ℚ) - ↑(xs.length%2) := by
      have intEq : (2 : Int)*((xs.length/2 : Nat) : Int) =
          (xs.length : Int) - ((xs.length%2 : Nat) : Int) := by omega
      have cast := congrArg (fun z : Int => (z : ℚ)) intEq
      push_cast at cast
      exact cast
    simp only [minimum,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
    linear_combination -(w : ℚ)*nEq
  constructor
  · rintro ⟨a,ha⟩
    have square := uniform_square a xs w
    have nonneg : (0 : ℚ) ≤ (w : ℚ) := by exact_mod_cast positive
    have mul := mul_le_mul_of_nonneg_left (parity_square_floor a xs) nonneg
    have le : ((minimum w xs.length : Int) : ℚ) ≤ (target : ℚ) := by linarith
    exact_mod_cast le
  · intro le
    obtain ⟨a,balance⟩ := balanced_tally xs distinct
    have square := uniform_square a xs w
    rw [balance] at square
    have numeric : ((minimum w xs.length : Int) : ℚ) ≤ (target : ℚ) := by exact_mod_cast le
    exact ⟨a,by linarith⟩

def distinctOrdered (xs : List Nat) : Finset Key := ((pairs xs).map (fun p => edge p.1 p.2)).toFinset

theorem ordered_keys {xs : List Nat} (unique : xs.Nodup) {r : Key} (hr : r ∈ distinctOrdered xs) :
    r.1 < r.2 := by
  have hd (ys : List Nat) (hu : ys.Nodup) : ∀ p ∈ pairs ys, p.1 ≠ p.2 := by
    induction ys with
    | nil => simp [pairs,tails]
    | cons x xs ih =>
      obtain ⟨fresh,sub⟩ := List.nodup_cons.mp hu
      intro p hp
      rw [pairs_cons] at hp
      rcases List.mem_append.mp hp with head | tail
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp head
        intro eq
        have xy : x = y := eq
        exact fresh (xy.symm ▸ hy)
      · exact ih sub p tail
  obtain ⟨⟨u,v⟩,present,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  have off := hd _ unique _ present
  unfold edge
  split <;> dsimp <;> omega

theorem uniform_decision_of_shape {e : Energy} {xs : List Nat} (distinct : xs.Nodup) {w : Int}
    (positive : 0 ≤ w) (template : e.2.Perm (uniform xs w)) :
    Feasible e ↔ minimum w xs.length ≤ e.1 := by
  have same (a : Nat → Bool) : energyCost a e.2 = energyCost a (uniform xs w) :=
    (template.map (couplingCost a)).sum_eq
  have sameFeasibility : Feasible e ↔ Feasible (e.1,uniform xs w) :=
    exists_congr (fun a => by rw [same])
  exact sameFeasibility.trans (uniform_feasible xs distinct w e.1 positive)

#print axioms uniform_square
#print axioms uniform_feasible
#print axioms ordered_keys

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
