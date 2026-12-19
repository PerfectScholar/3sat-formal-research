import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineHarvest

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

def binaryRow (r : Row) : AffineEquation Nat :=
  if r.length = 2 then
    ⟨r.map Prod.fst, ((r[0]?).getD (0,false)).2 == ((r[1]?).getD (0,false)).2⟩
  else ⟨[],true⟩

def binaryInput (f : Formula) : Bool := f.all (fun r => decide (r.length ≤ 2))

theorem binaryRow_exact {r : Row} (short : r.length ≤ 2) (a : Nat → Bool) :
    (binaryRow r).Holds a ↔ Mix a r := by
  obtain _ | ⟨⟨u,s⟩,rest⟩ := r
  · simp [binaryRow,AffineEquation.Holds,Mix]
  obtain _ | ⟨⟨v,t⟩,rest⟩ := rest
  · cases s <;> cases h : a u <;>
      simp [binaryRow,AffineEquation.Holds,Mix,Clause.eval_cons,Literal.eval,h]
  have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
  subst rest
  cases s <;> cases t <;> cases hu : a u <;> cases hv : a v <;>
    simp [binaryRow,AffineEquation.Holds,Mix,Clause.eval_cons,Literal.eval,Bool.add_eq_xor,hu,hv]

theorem binaryInput_exact {f : Formula} (short : binaryInput f = true) (a : Nat → Bool) :
    AffineSystem.Holds (f.map binaryRow) a ↔ f.evalNAE a = true := by
  rw [models_iff]
  simp only [AffineSystem.Holds,List.forall_mem_map]
  exact forall_congr' fun r => imp_congr_right fun used =>
    binaryRow_exact (of_decide_eq_true (List.all_eq_true.mp short r used)) a

def verdict (s : Board) : Option Bool :=
  if binaryInput s.2 then some (XORSAT.solve (s.1 ++ s.2.map binaryRow))
  else if XORSAT.solve s.1 then none else some false

theorem verdict_exact {s : Board} {b : Bool} (found : verdict s = some b) :
    b = true ↔ BoardSat s := by
  by_cases small : binaryInput s.2 = true
  · have same : XORSAT.solve (s.1 ++ s.2.map binaryRow) = b := by simpa [verdict,small] using found
    rw [← same,XORSAT.solve_eq_true_iff]
    simp only [XORSAT.Satisfiable,BoardSat,AffineSystem.Holds,List.forall_mem_append]
    exact exists_congr fun a => and_congr_right fun _ => binaryInput_exact small a
  · by_cases consistent : XORSAT.solve s.1 = true
    · simp [verdict,small,consistent] at found
    · have same : false = b := by simpa [verdict,small,consistent] using found
      constructor
      · intro yes
        exact Bool.noConfusion (same.trans yes)
      · rintro ⟨a,ha,_⟩
        exact (consistent ((XORSAT.solve_eq_true_iff s.1).mpr ⟨a,ha⟩)).elim

def solve (f : Formula) : Option Bool :=
  (verdict (close f)).orElse (fun _ => FourBoundary.solve f)

theorem solve_exact {f : Formula} {b : Bool} (found : solve f = some b) :
    b = true ↔ f.NAESatisfiable := by
  cases result : verdict (close f) with
  | none => exact FourBoundary.solve_exact (by simpa [solve,result] using found)
  | some out => exact (verdict_exact (result.trans (by simpa [solve,result] using found))).trans (close_sat f)

theorem solves_prior {f : Formula} {b : Bool} (old : FourBoundary.solve f = some b) : solve f = some b := by
  cases now : verdict (close f) with
  | none => simp [solve,now,old]
  | some a =>
    have same : (a = true) ↔ b = true :=
      ((verdict_exact now).trans (close_sat f)).trans (FourBoundary.solve_exact old).symm
    cases a <;> cases b <;> simp_all [solve]

#print axioms binaryRow_exact
#print axioms binaryInput_exact
#print axioms verdict_exact
#print axioms solve_exact
#print axioms solves_prior

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine
