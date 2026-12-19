import ResidualNAEQuadraticCliqueDensePairsPortFixed

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Iteration (Feasible)

set_option maxHeartbeats 5300000

def rawAt (m : Int) (e : Energy) : Energy :=
  let ns := owners e.2
  (e.1 - m * ns.length, e.2.map sourceRow ++ ns.map (lockRow m) ++ neutralRows (magnitude e.2) ns)

def strength (es : List Coupling) : Int := 9 * magnitude es

def pad (e : Energy) : Energy :=
  let c := Budget.normalize e
  Budget.normalize (rawAt (strength c.2) c)

def imbalance (a : Nat → Bool) (v : Nat) : Int :=
  (if a (anchor v) then 1 else 0) - (if a (mate v) then 1 else 0)

def total (a : Nat → Bool) (ns : List Nat) : Int := (ns.map (imbalance a)).sum

def band (ns : List Nat) : List Nat := ns.filter signBand

def complement (ns : List Nat) : List Nat := ns.filter (fun v => !signBand v)

private theorem append_cost (a : Nat → Bool) (xs ys : List Coupling) :
    energyCost a (xs ++ ys) = energyCost a xs + energyCost a ys := by
  simp [energyCost]

private theorem source_cost (a : Nat → Bool) (es : List Coupling) :
    energyCost a (es.map sourceRow) = energyCost (project a) es := by
  simp only [energyCost,List.map_map]
  rfl

private theorem lock_cost (a : Nat → Bool) (m : Int) (ns : List Nat) :
    energyCost a (ns.map (lockRow m)) = (m : ℚ) * (2 * (defects a ns : ℚ) - ns.length) := by
  induction ns with
  | nil => norm_num [energyCost,defects]
  | cons v vs ih =>
    simp only [List.map_cons,energyCost,List.sum_cons] at ih ⊢
    rw [ih]
    cases h : a (anchor v) <;> cases h' : a (mate v) <;>
      simp [lockRow,couplingCost,product,spin,defects,h,h'] <;> ring

private theorem imbalance_spin (a : Nat → Bool) (v : Nat) :
    spin (a (anchor v)) - spin (a (mate v)) = 2 * (imbalance a v : ℚ) := by
  cases h : a (anchor v) <;> cases h' : a (mate v) <;> norm_num [imbalance,spin,h,h']

private theorem imbalance_sq (a : Nat → Bool) (v : Nat) :
    (imbalance a v)^2 = if a (anchor v) != a (mate v) then 1 else 0 := by
  cases h : a (anchor v) <;> cases h' : a (mate v) <;> norm_num [imbalance,h,h']

private theorem imbalance_abs (a : Nat → Bool) (v : Nat) :
    |imbalance a v| = if a (anchor v) != a (mate v) then 1 else 0 := by
  cases h : a (anchor v) <;> cases h' : a (mate v) <;> norm_num [imbalance,h,h']

private theorem total_abs (a : Nat → Bool) (ns : List Nat) : |total a ns| ≤ (defects a ns : Int) := by
  induction ns with
  | nil => simp [total,defects]
  | cons v vs ih =>
    change |imbalance a v + total a vs| ≤ (defects a (v::vs) : Int)
    have le := abs_add_le (imbalance a v) (total a vs)
    rw [imbalance_abs] at le
    cases marked : (a (anchor v) != a (mate v)) <;> simp [defects,marked] at ih le ⊢ <;> omega

private theorem squares (a : Nat → Bool) (ns : List Nat) :
    (ns.map (fun v => ((imbalance a v : ℚ)^2))).sum = (defects a ns : ℚ) := by
  induction ns with
  | nil => simp [defects]
  | cons v vs ih =>
    have head : ((imbalance a v : ℚ)^2) = if a (anchor v) != a (mate v) then 1 else 0 := by
      cases h : a (anchor v) <;> cases h' : a (mate v) <;> norm_num [imbalance,h,h']
    simp only [List.map_cons,List.sum_cons,head,ih]
    cases h : (a (anchor v) != a (mate v))
    all_goals simp [defects,h,add_comm]

private theorem count_split (a : Nat → Bool) (ns : List Nat) :
    defects a ns = defects a (band ns) + defects a (complement ns) := by
  induction ns with
  | nil => rfl
  | cons v vs ih =>
    cases h : signBand v <;>
      cases p : (a (anchor v) != a (mate v)) <;> simp [defects,band,complement,h,p] at ih ⊢ <;> omega

private theorem total_split (a : Nat → Bool) (ns : List Nat) :
    total a ns = total a (band ns) + total a (complement ns) := by
  induction ns with
  | nil => rfl
  | cons v vs ih =>
    cases h : signBand v <;> simp [total,band,complement,h] at ih ⊢ <;> omega

private theorem band_length (es : List Coupling) : (band (owners es)).length = 8 := by
  have empty : ((liveNames es).map (· + 16)).filter signBand = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x seen valid
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp seen
    simp [signBand] at valid
  rw [band,owners,List.filter_append,empty,List.append_nil]
  decide

private theorem masked_sum (f : Nat → ℚ) (ns : List Nat) :
    (ns.map (fun v => if signBand v then f v else 0)).sum = ((band ns).map f).sum := by
  induction ns with
  | nil => rfl
  | cons v vs ih =>
    cases h : signBand v <;> simp [band,h] at ih ⊢ <;> rw [ih]

private theorem pair_formula (a : Nat → Bool) (k : Int) (p : Key) :
    energyCost a (neutralPair k p) = 4 * (bandWeight k p.1 p.2 : ℚ) *
      (imbalance a p.1 : ℚ) * (imbalance a p.2 : ℚ) := by
  have fact := fun v => imbalance_spin a v
  simp only [neutralPair,energyCost,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,uniformRow,
    couplingCost,edge_value,Int.cast_neg]
  linear_combination
    ((bandWeight k p.1 p.2 : ℚ) * (spin (a (anchor p.2)) - spin (a (mate p.2)))) * fact p.1 +
    (2 * (bandWeight k p.1 p.2 : ℚ) * (imbalance a p.1 : ℚ)) * fact p.2

theorem neutral_formula (a : Nat → Bool) (k : Int) (ns : List Nat) :
    energyCost a (neutralRows k ns) = 2 * (k : ℚ) *
      (((total a ns : ℚ)^2) - 2*(total a (band ns) : ℚ)^2 -
        (defects a ns : ℚ) + 2 * (defects a (band ns) : ℚ)) := by
  let f : Nat → ℚ := fun v => imbalance a v
  let g : Nat → ℚ := fun v => if signBand v then f v else 0
  have piece (p : Key) :
      energyCost a (neutralPair k p) = 4 * (k : ℚ) * (f p.1*f p.2 - 2*g p.1*g p.2) := by
    rw [pair_formula]
    cases u : signBand p.1 <;> cases v : signBand p.2 <;> simp [bandWeight,f,g,u,v] <;> ring
  have across (ps : List Key) :
      energyCost a (ps.flatMap (neutralPair k)) =
        4*(k : ℚ)*((ps.map fun p => f p.1*f p.2).sum - 2*(ps.map fun p => g p.1*g p.2).sum) := by
    induction ps with
    | nil => norm_num [energyCost]
    | cons p ps ih =>
      simp only [List.flatMap_cons,append_cost,List.map_cons,List.sum_cons,piece,ih]
      ring
  have sumReal (vs : List Nat) : ((vs.map f).sum : ℚ) = (total a vs : ℚ) := by
    simp [f,total,Function.comp_def]
  have maskSquare : (ns.map (fun v => (g v)^2)).sum = (defects a (band ns) : ℚ) := by
    have eq : (ns.map (fun v => (g v)^2)) = ns.map (fun v => if signBand v then (f v)^2 else 0) := by
      apply List.map_congr_left
      intro v _
      cases h : signBand v <;> simp [g,h]
    rw [eq,masked_sum]
    exact squares a (band ns)
  have allSquare : (ns.map (fun v => (f v)^2)).sum = (defects a ns : ℚ) := squares a ns
  have fg := pair_square f ns
  have gg := pair_square g ns
  rw [sumReal,allSquare] at fg
  change 2 * ((pairs ns).map (fun p => g p.1*g p.2)).sum + _ =
    (ns.map (fun v => if signBand v then f v else 0)).sum ^ 2 at gg
  rw [masked_sum,sumReal,maskSquare] at gg
  rw [neutralRows,across]
  linear_combination (2*(k : ℚ))*fg - (4*(k : ℚ))*gg

theorem scalar_bound (b c B C : Int) (hb : |B| ≤ b) (hc : |C| ≤ c) (width : b ≤ 8) :
    0 ≤ (B+C)^2 - 2*B^2 + 10*b + 8*c := by
  by_cases h : B = 0
  · have pb : 0 ≤ b := le_trans (abs_nonneg _) hb
    have pc : 0 ≤ c := le_trans (abs_nonneg _) hc
    nlinarith only [h,pb,pc,sq_nonneg C]
  · have near := abs_sub (B+C) C
    rw [add_sub_cancel_right] at near
    have low : 1 ≤ |B| := by have pos := abs_pos.mpr h; omega
    have high : |B| ≤ 8 := hb.trans width
    have box : 0 ≤ (|B|-1)*(8-|B|) := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)
    have square := sq_nonneg (|B+C|-4)
    have square₁ := sq_abs B
    have square₂ := sq_abs (B+C)
    nlinarith only [near,hb,hc,box,square,square₁,square₂]

theorem scaled_projection_cost (a : Nat → Bool) (e : Energy) :
    energyCost (project a) e.2 - (strength e.2 : ℚ) * (owners e.2).length ≤
      energyCost a (rawAt (strength e.2) e).2 := by
  let ns := owners e.2
  let k := magnitude e.2
  have width : (defects a (band ns) : Int) ≤ 8 := by
    exact_mod_cast (show defects a (band ns) ≤ 8 from
      (List.countP_le_length ..).trans (band_length e.2).le)
  have lower := scalar_bound (defects a (band ns)) (defects a (complement ns))
    (total a (band ns)) (total a (complement ns)) (total_abs a _) (total_abs a _) width
  have d : (defects a ns : ℚ) = (defects a (band ns) : ℚ) + (defects a (complement ns) : ℚ) := by
    exact_mod_cast count_split a ns
  have s : (total a ns : ℚ) = (total a (band ns) : ℚ) + (total a (complement ns) : ℚ) := by
    exact_mod_cast total_split a ns
  have lo : (0 : ℚ) ≤ ((total a (band ns) : ℚ) + total a (complement ns))^2 -
      2*(total a (band ns) : ℚ)^2 + 10*(defects a (band ns) : ℚ) + 8*(defects a (complement ns) : ℚ) := by
    exact_mod_cast lower
  have kp : (0 : ℚ) ≤ k := by exact_mod_cast (magnitude_positive e.2).le
  have scaled := mul_nonneg (show (0 : ℚ) ≤ 2*k by positivity) lo
  simp only [rawAt,append_cost,source_cost,lock_cost,neutral_formula]
  change energyCost (project a) e.2 - (strength e.2 : ℚ)*ns.length ≤
    energyCost (project a) e.2 + (strength e.2 : ℚ)*(2*(defects a ns : ℚ)-ns.length) +
    2*(k : ℚ)*((total a ns : ℚ)^2 - 2*(total a (band ns) : ℚ)^2 -
      (defects a ns : ℚ) + 2*(defects a (band ns) : ℚ))
  rw [d,s,show (strength e.2 : ℚ) = 9*(k : ℚ) by simp [strength,k]]
  linarith only [scaled]

theorem rawAt_lift_cost (a : Nat → Bool) (e : Energy) (m : Int) :
    energyCost (lift a) (rawAt m e).2 =
      energyCost a e.2 - (m : ℚ) * (owners e.2).length := by
  have no (ns : List Nat) : defects (lift a) ns = 0 := by simp [defects,lift_agrees]
  have balanced (ns : List Nat) : total (lift a) ns = 0 := by
    have eq (v : Nat) : imbalance (lift a) v = 0 := by simp [imbalance,lift_agrees]
    have zeros : ns.map (imbalance (lift a)) = ns.map (fun _ => (0 : Int)) :=
      List.map_congr_left (fun v _ => eq v)
    simp [total,zeros]
  simp [rawAt,append_cost,source_cost,lock_cost,neutral_formula,no,balanced,project_lift]
  ring

theorem soft_raw_exact (e : Energy) : Feasible (rawAt (strength e.2) e) ↔ Feasible e := by
  constructor
  · rintro ⟨a,ok⟩
    refine ⟨project a,?_⟩
    have round := scaled_projection_cost a e
    change energyCost a (rawAt (strength e.2) e).2 ≤
      ((e.1-strength e.2*(owners e.2).length : Int) : ℚ) at ok
    change energyCost (project a) e.2 ≤ (e.1 : ℚ)
    push_cast at ok
    linarith only [round,ok]
  · rintro ⟨a,ok⟩
    refine ⟨lift a,?_⟩
    change energyCost (lift a) (rawAt (strength e.2) e).2 ≤
      ((e.1-strength e.2*(owners e.2).length : Int) : ℚ)
    rw [rawAt_lift_cost]
    push_cast
    exact sub_le_sub_right ok _

theorem pad_exact (e : Energy) : Feasible (pad e) ↔ Feasible e :=
  (Budget.normalize_feasible _).trans ((soft_raw_exact _).trans (Budget.normalize_feasible e))

private def witness (x : Nat) : Bool :=
  if 8 ≤ x/2 then x%2 == 0 else if x/2 < 4 then x%2 == 1 else false

theorem nine_is_sharp (m : Int) (low : m < 9) :
    Feasible (rawAt m (-1,[])) ∧ ¬ Feasible (-1,[]) := by
  constructor
  · refine ⟨witness,?_⟩
    have a : total witness (owners []) = 4 := by decide +kernel
    have b : total witness (band (owners [])) = 8 := by decide +kernel
    have d : defects witness (owners []) = 12 := by decide +kernel
    have db : defects witness (band (owners [])) = 8 := by decide +kernel
    have n : (owners []).length = 16 := by decide +kernel
    have k : magnitude [] = 1 := rfl
    change energyCost witness (rawAt m (-1,[])).2 ≤ (((-1 : Int) - m*(owners []).length) : Int)
    rw [show (rawAt m (-1,[])).2 = ([] : List Coupling).map sourceRow ++
        (owners []).map (lockRow m) ++ neutralRows (magnitude []) (owners []) from rfl]
    rw [append_cost,append_cost,source_cost,lock_cost,neutral_formula,a,b,d,db,n,k]
    norm_num [energyCost]
    have bound : (m : ℚ) ≤ 8 := by exact_mod_cast (show m ≤ 8 by omega)
    linarith only [bound]
  · rintro ⟨a,h⟩
    norm_num [energyCost] at h

#print axioms neutral_formula
#print axioms scalar_bound
#print axioms scaled_projection_cost
#print axioms pad_exact
#print axioms nine_is_sharp

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
