import ModThreePairMasks
import ModThreeCoordinateMasksSolve
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

namespace CanonicalResidual.ModThreeDense.PairMasks

open Cslib.Logic.PL Cslib.Complexity
open Signatures
open CoordinateMasks (active coordinates BooleanSat)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
  (basis basis_width basis_value)

set_option maxHeartbeats 1750000
set_option maxRecDepth 16000

private theorem as_bit : ∀ x : F,x ≠ 2 → bit (x == 1) = x := by decide +kernel

private theorem bool_seed {a : List F} {n : Nat} (len : a.length = n)
    (binary : ∀ x ∈ a,x ≠ 2) : ∃ b : Nat → Bool,seed n b = a := by
  let b (j : Nat) := a.getD j 0 == 1
  refine ⟨b,List.ext_getElem (by simp [seed,len]) ?_⟩
  intro i hs ha
  rw [show (seed n b)[i] = bit (b i) by simp [seed,List.getElem_range]]
  simp only [b,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,Option.getD_some]
  exact as_bit _ (binary a[i] (List.getElem_mem ha))

theorem boolean_coordinates_exact {q : Input} (width : Width q.width q.rows)
    (feasible : Satisfiable q.width q.rows) :
    (∃ a : Nat → Bool,∀ r ∈ coordinates q.width (trace q.width q.rows),
      value r (seed q.width a) ≠ 2) ↔ BooleanSat q := by
  constructor
  · rintro ⟨a,model⟩
    exact (CoordinateMasks.coordinateValues_exact width feasible).mp
      ⟨seed q.width a,by simp [seed],model⟩
  · rintro ⟨a,len,model,binary⟩
    obtain ⟨b,back⟩ := bool_seed len binary
    refine ⟨b,?_⟩
    intro r hr
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp hr
    have bound : i < a.length := len.symm ▸ List.mem_range.mp used
    rw [back,signature_exact,normal_value width (basis_width ..) len model,← len,
      basis_value a i bound]
    exact binary _ (List.getElem_mem bound)

def verdict (rows : System) : Option Bool := (build rows).map TwoSAT.solve

theorem verdict_exact {rows : System} {n : Nat} (width : Width n rows) {b : Bool}
    (hit : verdict rows = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ rows,value r (seed n a) ≠ 2 := by
  obtain ⟨f,made,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (build_width made)]
  exact exists_congr fun a => build_eval width made a

def solve (q : Input) : Option Bool :=
  if checks q then (prepare q).elim (some false) (fun ps => verdict (coordinates q.width ps))
  else none

theorem coordinate_width (n : Nat) (sys : System) : Width n (coordinates n (trace n sys)) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rw [signature_exact,normal_length,trace_length]

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ BooleanSat q := by
  unfold solve at hit
  split at hit
  · rename_i checked
    have width : Width q.width q.rows := by
      simpa only [checks,Width,List.all_eq_true,beq_iff_eq] using checked
    rw [prepare_exact q width] at hit
    by_cases live : ModThreeDense.decide q = true
    · have yes : Satisfiable q.width q.rows := ((decide_exact q).mp live).2
      have step : verdict (coordinates q.width (trace q.width q.rows)) = some b := by
        simpa only [ite_eq_left live,Option.elim_some] using hit
      exact (verdict_exact (coordinate_width q.width q.rows) step).trans (boolean_coordinates_exact width yes)
    · have off : ¬ Satisfiable q.width q.rows := fun model => live ((decide_exact q).mpr ⟨width,model⟩)
      have eq : false = b := by simpa only [ite_eq_right live,Option.elim_none,Option.some.injEq] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,len,model,_⟩ => off ⟨a,len,model⟩)
  · simp at hit

theorem solve_available {q : Input} {ps : Trace} (checked : checks q = true)
    (ready : prepare q = some ps)
    (small : ∀ r ∈ coordinates q.width ps,(active r.coeffs 0).length ≤ 2) :
    ∃ b,solve q = some b := by
  obtain ⟨f,got⟩ := build_exists (rows := coordinates q.width ps)
    (fun r hr => decide_eq_true (small r hr))
  exact ⟨TwoSAT.solve f,by simp [solve,checked,ready,verdict,got]⟩

private theorem available_of_unary {r : Row} (h : (CoordinateMasks.describe r).isSome = true) :
    (active r.coeffs 0).length ≤ 2 := by
  cases h0 : active r.coeffs 0 with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => simp [CoordinateMasks.describe,h0] at h

theorem solve_retains {q : Input} {b : Bool} (old : CoordinateMasks.solve q = some b) :
    solve q = some b := by
  by_cases checked : checks q = true
  · cases ready : prepare q with
    | none => simpa [CoordinateMasks.solve,solve,checked,ready] using old
    | some ps =>
      have won : CoordinateMasks.run q.width (coordinates q.width ps) = some b := by
        simpa [CoordinateMasks.solve,checked,ready] using old
      have full : (coordinates q.width ps).all (fun r => (CoordinateMasks.describe r).isSome) = true := by
        by_contra fails
        simp [CoordinateMasks.run,fails] at won
      obtain ⟨c,new⟩ := solve_available checked ready
        (fun r hr => available_of_unary (List.all_eq_true.mp full r hr))
      have eq := Bool.eq_iff_iff.mpr ((solve_exact new).trans (CoordinateMasks.solve_exact old).symm)
      simpa [eq] using new
  · simp [CoordinateMasks.solve,checked] at old

end CanonicalResidual.ModThreeDense.PairMasks

