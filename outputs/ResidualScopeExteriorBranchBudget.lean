import ResidualScopeExteriorBranch

/-! Clause-evaluation bounds charge exterior checks, extraction and final completion. -/
namespace CanonicalResidual.PinSummary.ExteriorScope

open Cslib.Logic.PL

def localClauseBudget (cap : Nat) (f : CNF Nat) (probes : List (List Nat)) (s : List Nat) : Nat :=
  (probes.length+1) * ((interior cap s).length * f.length)

def clauseBudget (cap : Nat) (f : CNF Nat) (probes : List (List Nat)) : Nat → List Nat → Nat
  | 0,s => localClauseBudget cap f probes s
  | r+1,s =>
    localClauseBudget cap f probes s +
      match firstBad cap f probes s with
      | none => 0
      | some a =>
        ((branchTrace cap f s a).map (fun v => clauseBudget cap f probes r (v::s))).sum

theorem clauseBudget_le_visits (d r : Nat) (f : CNF Nat) (probes : List (List Nat)) (s : List Nat)
    (room : s.length+r ≤ d) :
    clauseBudget (2^d) f probes r s ≤
      visits (2^d) f probes r s * ((probes.length+1)*(2^d*f.length)) := by
  let per := (probes.length+1)*(2^d*f.length)
  have oneCost (s : List Nat) (small : s.length ≤ d) : localClauseBudget (2^d) f probes s ≤ per := by
    have can := Nat.pow_le_pow_right (by decide : 0 < 2) small
    unfold localClauseBudget per
    rw [interior_count,interiorWidth,ite_eq_left can]
    gcongr
  induction r generalizing s with
  | zero => simpa [clauseBudget,visits,per] using oneCost s (by omega)
  | succ r ih =>
    have here := oneCost s (by omega)
    cases blocked : firstBad (2^d) f probes s with
    | none => simpa [clauseBudget,visits,blocked,per] using here
    | some a =>
      let xs := branchTrace (2^d) f s a
      have child (ys : List Nat) :
          (ys.map (fun v => clauseBudget (2^d) f probes r (v::s))).sum ≤
            (ys.map (fun v => visits (2^d) f probes r (v::s))).sum * per := by
        induction ys with
        | nil => simp
        | cons v tail h =>
          have one := ih (v::s) (by simp; omega)
          simp only [List.map_cons,List.sum_cons,Nat.add_mul]
          exact Nat.add_le_add one h
      rw [clauseBudget,visits,blocked]
      change localClauseBudget (2^d) f probes s +
          (xs.map (fun v => clauseBudget (2^d) f probes r (v::s))).sum ≤
        (1 + (xs.map (fun v => visits (2^d) f probes r (v::s))).sum) * per
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add here (child xs)

def treeBudgetFactor (d : Nat) : Nat :=
  ((3*2^d+1)^(d+1)+1) * (4*(precision (footprint d)+1)^2+1) * 2^d

theorem total_clauseBudget (d : Nat) (f : CNF Nat) (wide : WidthThree f) :
    let probes := exteriorMasks (precision (footprint d)) f
    clauseBudget (2^d) f probes d [] + 2^d*f.length ≤
      treeBudgetFactor d * (f.numVars+1)^2 * f.length := by
  let k := precision (footprint d)
  let probes := exteriorMasks k f
  let n := f.numVars
  let v := (3*2^d+1)^(d+1)
  let m := f.length
  let c := 4*(k+1)^2+1
  change clauseBudget (2^d) f probes d [] + 2^d*m ≤
    ((v+1)*c*2^d)*(n+1)^2*m
  have tbl := exteriorMasks_count k f
  have dims : n*k+1 ≤ (n+1)*(k+1) := by nlinarith
  have probes_le : probes.length+1 ≤ c*(n+1)^2 := by
    calc
      _ ≤ 4*(n*k+1)^2+1 := by exact Nat.add_le_add_right tbl _
      _ ≤ 4*((n+1)*(k+1))^2+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dims 2)) _
      _ ≤ _ := by
        have one : 1 ≤ (n+1)^2 := by
          have positive : 0 < (n+1)^2 := by positivity
          omega
        rw [mul_pow]
        calc
          _ ≤ 4*((n+1)^2*(k+1)^2)+(n+1)^2 := Nat.add_le_add_left one _
          _ = _ := by unfold c; ring
  have nodes := visits_bound wide (d := d) (r := d) (s := []) (by simp)
  have aggregate := clauseBudget_le_visits d d f probes [] (by simp)
  have per : 2^d*m ≤ c*(n+1)^2*(2^d*m) := by
    calc
      _ = 1*(2^d*m) := by simp
      _ ≤ _ := by
        have positive : 0 < c*(n+1)^2 := by unfold c; positivity
        exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ v * ((c*(n+1)^2)*(2^d*m)) + 2^d*m := by
      exact Nat.add_le_add_right (aggregate.trans
        (Nat.mul_le_mul nodes (Nat.mul_le_mul_right _ probes_le))) _
    _ ≤ v * ((c*(n+1)^2)*(2^d*m)) + c*(n+1)^2*(2^d*m) :=
      Nat.add_le_add_left per _
    _ = _ := by ring

end CanonicalResidual.PinSummary.ExteriorScope
