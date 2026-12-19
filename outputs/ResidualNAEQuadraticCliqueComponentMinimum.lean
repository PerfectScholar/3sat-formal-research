import ResidualNAEQuadraticCliqueGaugeEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum

open Iteration (Feasible evalInteger evalInteger_exact)
open Scaled (Factors)

set_option maxHeartbeats 3400000

def IsMinimum (es : List Coupling) (value : Int) : Prop :=
  (∃ a : Nat → Bool, evalInteger es a = value) ∧ ∀ a : Nat → Bool, value ≤ evalInteger es a

def difference (total s : Nat) : Nat := (2*(s : Int)-(total : Int)).natAbs

def bestDifference (xs : List Nat) (cap : Nat) : Nat :=
  let sums := Scaled.reachSums (List.range (min xs.sum cap+1)) xs
  (sums.map (difference xs.sum)).foldl min xs.sum

def unscale (d : Nat) (x : Int) : Int :=
  let mag : Int := (x.natAbs/(2*d) : Nat)
  if 0 ≤ x then mag else -mag

private theorem unscale_mul {d : Nat} (positive : 0 < d) (v : Int) :
    unscale d (2*(d : Int)*v) = v := by
  have abs : (2*(d : Int)*v).natAbs = (2*d)*v.natAbs := by norm_num [Int.natAbs_mul]
  have divisor : 0 < 2*d := Nat.mul_pos (by decide) positive
  have positiveInt : (0 : Int) < 2*(d : Int) := by exact_mod_cast divisor
  rw [unscale,abs,Nat.mul_div_cancel_left _ divisor]
  by_cases h : 0 ≤ v
  · simp [mul_nonneg positiveInt.le h,Int.natAbs_of_nonneg h]
  · have neg : v < 0 := lt_of_not_ge h
    have below := (mul_neg_of_pos_of_neg positiveInt neg).not_ge
    simp only [below,ite_false,← Int.natAbs_neg v,Int.natAbs_of_nonneg (by omega : 0 ≤ -v),neg_neg]

private theorem min_fold (xs : List Nat) (x : Nat) :
    xs.foldl min x ≤ x ∧ (∀ y ∈ xs,xs.foldl min x ≤ y) ∧ xs.foldl min x ∈ x::xs := by
  induction xs generalizing x with
  | nil => simp
  | cons a as ih =>
    obtain ⟨l,h,m⟩ := ih (min x a)
    refine ⟨l.trans (min_le_left ..),?_,?_⟩
    · intro y used
      rcases List.mem_cons.mp used with rfl | tail
      · exact l.trans (min_le_right ..)
      · exact h y tail
    · rcases List.mem_cons.mp m with atHead | tail
      · rcases min_choice x a with eq | eq
        · exact List.mem_cons.mpr (.inl (atHead.trans eq))
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (atHead.trans eq))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)

theorem best_difference_exact {xs : List Nat} {cap : Nat} (covered : xs.sum ≤ cap) :
    (∃ ys : List Nat,ys.Sublist xs ∧ difference xs.sum ys.sum = bestDifference xs cap) ∧
    ∀ ys : List Nat, ys.Sublist xs → bestDifference xs cap ≤ difference xs.sum ys.sum := by
  let sums := Scaled.reachSums (List.range (min xs.sum cap+1)) xs
  have enough : xs.sum ≤ min xs.sum cap := le_min (le_refl _) covered
  obtain ⟨_,lower,attained⟩ := min_fold (sums.map (difference xs.sum)) xs.sum
  refine ⟨?_,?_⟩
  · rcases List.mem_cons.mp attained with init | later
    · refine ⟨[],List.nil_sublist _,?_⟩
      have zero : difference xs.sum 0 = xs.sum := by
        simp only [difference,Int.natCast_zero,mul_zero,zero_sub,Int.natAbs_neg,Int.natAbs_natCast]
      simpa only [List.sum_nil,zero,bestDifference,sums] using init.symm
    · obtain ⟨s,hit,read⟩ := List.mem_map.mp later
      obtain ⟨ys,sub,rfl⟩ := (Scaled.reachable_sums_exact enough s).mp hit
      exact ⟨ys,sub,read⟩
  · intro ys sub
    have hit : ys.sum ∈ sums := (Scaled.reachable_sums_exact enough _).mpr ⟨ys,sub,rfl⟩
    exact lower _ (List.mem_map_of_mem hit)

def positiveMinimum (cap : Nat) (fs : Factors) : Int :=
  let w := fs.2.map Prod.snd
  unscale fs.1 ((bestDifference w cap : Int)^2 - (diagonal fs.2 : Int))

private theorem spectrum {es : List Coupling} {ns : List Nat} {fs : Factors}
    (fits : Scaled.Fits es ns fs) (nd : ns.Nodup) (v : ℚ) :
    (∃ a : Nat → Bool, energyCost a es = v) ↔
      ∃ ys : List Nat, ys.Sublist (fs.2.map Prod.snd) ∧
        (2*(ys.sum : ℚ)-((fs.2.map Prod.snd).sum : ℚ))^2 = 2*(fs.1 : ℚ)*v + (diagonal fs.2 : ℚ) := by
  obtain ⟨positive,names,_,_,perm⟩ := fits
  have unique : (fs.2.map Prod.fst).Nodup := names.symm ▸ nd
  refine Iff.trans (exists_congr fun a => ?_) (weighted_cost_iff_sublist unique _)
  have gain : (0 : ℚ) < 2*(fs.1 : ℚ) := mul_pos (by decide) (by exact_mod_cast positive)
  have cost : energyCost a (Scaled.scaleRows fs.1 es) = energyCost a (weightedRows fs.2) := (perm.map _).sum_eq
  rw [← cost,Scaled.scaled_cost]
  exact (mul_right_inj' (ne_of_gt gain)).symm

private theorem cast_difference (total sum : Nat) :
    (difference total sum : ℚ)^2 = (2*(sum : ℚ)-(total : ℚ))^2 := by
  have eq (i : Int) : ((i.natAbs : Int)^2) = i^2 := by
    rw [Int.natCast_natAbs, sq_abs]
  simpa only [difference,Int.cast_pow,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    using congrArg (fun i : Int => (i : ℚ)) (eq (2*(sum : Int)-(total : Int)))

theorem positive_minimum_exact {es : List Coupling} {ns : List Nat} {fs : Factors} {cap : Nat}
    (fits : Scaled.Fits es ns fs) (nd : ns.Nodup) (covered : (fs.2.map Prod.snd).sum ≤ cap) :
    IsMinimum es (positiveMinimum cap fs) := by
  let xs := fs.2.map Prod.snd
  let k := bestDifference xs cap
  let v0 : ℚ := ((k : ℚ)^2-(diagonal fs.2 : ℚ))/(2*(fs.1 : ℚ))
  have factorPositive : (0 : ℚ) < 2*(fs.1 : ℚ) := mul_pos (by decide) (by exact_mod_cast fits.1)
  have value : 2*(fs.1 : ℚ)*v0 + (diagonal fs.2 : ℚ) = (k : ℚ)^2 := by
    dsimp [v0]
    rw [mul_comm (2*(fs.1 : ℚ)),div_mul_cancel₀ _ (ne_of_gt factorPositive)]
    ring
  obtain ⟨⟨ys,sub,hit⟩,lower⟩ := best_difference_exact covered
  have read : (2*(ys.sum : ℚ)-(xs.sum : ℚ))^2 = (k : ℚ)^2 := by
    rw [← cast_difference,hit]
  obtain ⟨a,equal⟩ := (spectrum fits nd v0).mpr ⟨ys,sub,read.trans value.symm⟩
  let best := evalInteger es a
  have integerRead : (best : ℚ) = v0 := (evalInteger_exact _ _).trans equal
  have exactInteger : (k : Int)^2 - (diagonal fs.2 : Int) = 2*(fs.1 : Int)*best := by
    have copy : (k : ℚ)^2 - (diagonal fs.2 : ℚ) = 2*(fs.1 : ℚ)*(best : ℚ) := by
      rw [integerRead]
      linarith only [value]
    exact_mod_cast copy
  have minimum : positiveMinimum cap fs = best := by
    change unscale fs.1 ((k : Int)^2 - (diagonal fs.2 : Int)) = best
    rw [exactInteger,unscale_mul fits.1]
  refine ⟨⟨a,minimum.symm⟩,fun b => ?_⟩
  obtain ⟨zs,used,v⟩ := (spectrum fits nd (energyCost b es)).mp ⟨b,rfl⟩
  have small : (k : ℚ)^2 ≤ (difference xs.sum zs.sum : ℚ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (lower zs used) 2
  rw [cast_difference,v,← value] at small
  have go := (mul_le_mul_iff_right₀ factorPositive).mp (le_of_add_le_add_right small)
  rw [← integerRead,← evalInteger_exact] at go
  rw [minimum]
  exact_mod_cast go

theorem floor_minimum {es : List Coupling} {a : Nat → Bool} (h : Gauge.Switches true es a) :
    IsMinimum es (Budget.floor es) := by
  have someModel := (Gauge.all_preferred_floor (e := (Budget.floor es,es)) h).mpr (le_refl _)
  obtain ⟨b,score⟩ := someModel
  have bound := Budget.floor_bound b es
  have atMost : evalInteger es b ≤ Budget.floor es := by
    change energyCost b es ≤ (Budget.floor es : ℚ) at score
    rw [← evalInteger_exact] at score
    exact_mod_cast score
  exact ⟨⟨b,le_antisymm atMost bound⟩,fun v => Budget.floor_bound v es⟩

theorem positive_switch_minimum {es : List Coupling} {g : Nat → Bool} {v : Int}
    (flip : Gauge.Switches false es g) (optimum : IsMinimum (Gauge.magnitudes es) v) : IsMinimum es v := by
  have same (a : Nat → Bool) : evalInteger es a = evalInteger (Gauge.magnitudes es) (Gauge.switchAssignment g a) := by
    have read : energyCost a es = energyCost (Gauge.switchAssignment g a) (Gauge.magnitudes es) := by
      simpa [spin] using Gauge.switch_energy flip a
    rw [← evalInteger_exact,← evalInteger_exact] at read
    exact_mod_cast read
  obtain ⟨⟨a,value⟩,lower⟩ := optimum
  exact ⟨⟨Gauge.switchAssignment g a,by rw [same,Gauge.switch_twice,value]⟩,fun b => by rw [same]; exact lower _⟩

def minimize (clauses : Nat) (es : List Coupling) : Option Int :=
  if Gauge.switchable true es then some (Budget.floor es)
  else if Gauge.switchable false es then
    (Scaled.recoverOn (Gauge.magnitudes es) (liveNames es)).bind (fun fs =>
      let cap := Scaled.limit clauses fs.2.length
      if (fs.2.map Prod.snd).sum ≤ cap then some (positiveMinimum cap fs) else none)
  else none

theorem minimize_exact {clauses : Nat} {es : List Coupling} {v : Int} (norm : Fixed.Canonical es)
    (h : minimize clauses es = some v) : IsMinimum es v := by
  cases negative : Gauge.switchable true es with
  | true =>
    have eq := Option.some.inj (by simpa [minimize,negative] using h)
    obtain ⟨a,flip⟩ := (Gauge.switchable_exact true es).mp negative
    exact eq ▸ floor_minimum flip
  | false =>
    cases positive : Gauge.switchable false es with
    | false => simp [minimize,negative,positive] at h
    | true =>
      cases choose : Scaled.recoverOn (Gauge.magnitudes es) (liveNames es) with
      | none => simp [minimize,negative,positive,choose] at h
      | some fs =>
        let cap := Scaled.limit clauses fs.2.length
        by_cases enough : (fs.2.map Prod.snd).sum ≤ cap
        · have useful : (fs.2.map Prod.snd).sum ≤ Scaled.limit clauses fs.2.length := enough
          have reply : positiveMinimum cap fs = v := Option.some.inj
            (by simpa [minimize,negative,positive,choose,useful] using h)
          obtain ⟨g,flip⟩ := (Gauge.switchable_exact false es).mp positive
          have certificate := Scaled.recover_exact (Gauge.magnitude_canonical norm) choose
          exact reply ▸ positive_switch_minimum flip (positive_minimum_exact certificate (Iteration.live_nodup _) enough)
        · have over : ¬ (fs.2.map Prod.snd).sum ≤ Scaled.limit clauses fs.2.length := enough
          simp [minimize,negative,positive,choose,over] at h

def Supported (es : List Coupling) : Prop := Gauge.switchable true es = true ∨
  Gauge.switchable false es = true ∧ 3 ≤ (liveNames es).length ∧
    Scaled.Representable (Gauge.magnitudes es) (liveNames es)

theorem minimize_total {clauses : Nat} {es : List Coupling} (norm : Fixed.Canonical es)
    (mass : absoluteMass es ≤ 3*clauses) (supported : Supported es) : ∃ v,minimize clauses es = some v := by
  cases negative : Gauge.switchable true es with
  | true => exact ⟨Budget.floor es,by simp [minimize,negative]⟩
  | false =>
    obtain bad | ⟨positive,enough,shape⟩ := supported
    · simp [negative] at bad
    let ns := liveNames es
    let fs := Scaled.candidate (Gauge.magnitudes es) ns
    have hit : Scaled.recoverOn (Gauge.magnitudes es) ns = some fs := Scaled.recover_complete
      (Gauge.magnitude_canonical norm) (Iteration.live_nodup _) enough shape
    have count : fs.2.length = ns.length := by simp [fs,Scaled.candidate,label]
    have within : (fs.2.map Prod.snd).sum ≤ Scaled.limit clauses fs.2.length := by
      change vertexSum fs.2 ≤ _
      rw [count]
      apply (Scaled.score_sum_bound _ _).trans
      rw [Gauge.magnitude_mass]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mass _)
    refine ⟨positiveMinimum (Scaled.limit clauses fs.2.length) fs,?_⟩
    simp [minimize,negative,positive,hit,within,ns]

#print axioms best_difference_exact
#print axioms positive_minimum_exact
#print axioms minimize_exact
#print axioms minimize_total

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.ComponentMinimum
