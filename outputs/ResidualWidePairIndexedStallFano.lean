import ResidualWidePairIndexedClosure

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Fano

open Cslib.Logic.PL

def lines : List (List Nat) :=
  [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]

def represent (geometry : List (List Nat)) : CNF Nat :=
  geometry.flatMap fun row => [row.map (fun v => (v,true)), row.map (fun v => (v,false))]

def full : CNF Nat := represent lines

def punctured : CNF Nat := represent (lines.drop 1)

private def separated (x y : Bool) : Int := if x != y then 1 else 0

private theorem separated_formula (x y : Bool) :
    separated x y = (x.toNat : Int) + y.toNat - 2 * x.toNat * y.toNat := by
  cases x <;> cases y <;> decide

private theorem bit_square (x : Bool) : (x.toNat : Int)^2 = x.toNat := by
  cases x <;> decide

private theorem line_separation {a : Nat → Bool} {x y z : Nat}
    (mixed : (represent [[x,y,z]]).eval a = true) :
    separated (a x) (a y) + separated (a x) (a z) + separated (a y) (a z) = 2 := by
  have eval : (represent [[x,y,z]]).eval a =
      ((a x || a y || a z) && (!a x || !a y || !a z)) := by
    simp [represent,CNF.eval_cons,Clause.eval_cons,Bool.or_assoc]
  rw [eval] at mixed
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;> simp_all [separated]

private theorem total_separation (a b c d e f g : Bool) :
    (separated a b + separated a c + separated b c) +
    (separated a d + separated a e + separated d e) +
    (separated a f + separated a g + separated f g) +
    (separated b d + separated b f + separated d f) +
    (separated b e + separated b g + separated e g) +
    (separated c d + separated c g + separated d g) +
    (separated c e + separated c f + separated e f) =
      let k : Int := (a.toNat : Int) + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat + g.toNat
      k * (7-k) := by
  simp only [separated_formula]
  linear_combination bit_square a + bit_square b + bit_square c +
    bit_square d + bit_square e + bit_square f + bit_square g

theorem full_unsat : ¬ full.Satisfiable := by
  rintro ⟨assign,model⟩
  have holds (r : List Nat) (hr : r ∈ lines) : (represent [r]).eval assign = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro q used
    apply (CNF.eval_eq_true_iff ..).mp model
    simp only [full,represent,List.mem_flatMap]
    refine ⟨r,hr,?_⟩
    simpa only [represent,List.flatMap_cons,List.flatMap_nil,List.append_nil] using used
  have d0 := line_separation (holds [0,1,2] (by decide))
  have d1 := line_separation (holds [0,3,4] (by decide))
  have d2 := line_separation (holds [0,5,6] (by decide))
  have d3 := line_separation (holds [1,3,5] (by decide))
  have d4 := line_separation (holds [1,4,6] (by decide))
  have d5 := line_separation (holds [2,3,6] (by decide))
  have d6 := line_separation (holds [2,4,5] (by decide))
  have total := total_separation (assign 0) (assign 1) (assign 2) (assign 3)
    (assign 4) (assign 5) (assign 6)
  let k : Int := ((assign 0).toNat : Int) + (assign 1).toNat + (assign 2).toNat +
    (assign 3).toNat + (assign 4).toNat + (assign 5).toNat + (assign 6).toNat
  change _ = k * (7-k) at total
  rw [d0,d1,d2,d3,d4,d5,d6] at total
  have consecutive : 0 ≤ (k-3)*(k-4) := by
    by_cases small : k ≤ 3
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith

theorem punctured_sat : punctured.Satisfiable :=
  ⟨fun v => v < 3,by decide +kernel⟩

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Fano

