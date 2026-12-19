import ResidualTernaryAffineHullFanoRecognition

/-! Choosing new short clause blocks cannot move a tautological Fano affine frame. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

def BlockStep (cap : Nat) (before after : Equations) : Prop :=
  ∀ e ∈ after, e ∈ before ∨ ∃ t : Form, t ⊆ fano ∧ t.length ≤ cap ∧
    ∀ a : Assignment, before.Holds a → t.eval a = true → e.Holds a

theorem step_stays_tautological {cap : Nat} (small : cap ≤ 10) {before after : Equations}
    (noInformation : ∀ a : Assignment, before.Holds a) (step : BlockStep cap before after) (a : Assignment) :
    after.Holds a := by
  intro e used
  rcases step e used with old | learned
  · exact noInformation a e old
  · obtain ⟨t,subset,width,law⟩ := learned
    exact full_affine_through_ten subset (width.trans small) (fun b => law b (noInformation b)) a

theorem trace_stays_tautological {cap : Nat} (small : cap ≤ 10) (states : Nat → Equations)
    (seedTaut : ∀ a : Assignment, (states 0).Holds a)
    (steps : ∀ k, BlockStep cap (states k) (states (k+1))) (k : Nat) (a : Assignment) :
    (states k).Holds a := by
  induction k generalizing a with
  | zero => exact seedTaut a
  | succ j ih => exact step_stays_tautological small ih (steps j) a

theorem fano_taut_stable (ns : Names) (g : Equations) (taut : ∀ a : Assignment, g.Holds a) :
    Stable (ns,fano) g := by
  intro a _ e heard
  obtain ⟨⟨r,s⟩,pair,listed⟩ := List.mem_flatMap.mp heard
  obtain ⟨hr,hs⟩ := pairs_mem.mp pair
  have subset : ([r,s] : Form) ⊆ fano := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact hr
    · exact hs
  apply full_affine_through_ten subset (show 2 ≤ 10 from by decide) _ a
  intro b fits
  exact pairSummary_preserves ns (g,(r,s)) (taut b)
    ((CNF.eval_eq_true_iff ..).mp fits r (by simp))
    ((CNF.eval_eq_true_iff ..).mp fits s (by simp)) e listed

theorem fano_rounds_constant (g : Equations) (taut : ∀ a : Assignment, g.Holds a) (n : Nat) :
    Saturation.rounds (g,fano) n = initial g := by
  have base (a : Assignment) : (initial g).Holds a := (initial_exact g a).mpr (taut a)
  have fixed : advance (plan (g,fano)) (initial g) = initial g :=
    (advance_fixed_iff _ _).mpr (fano_taut_stable _ _ base)
  exact Function.iterate_fixed fixed n

theorem fano_close_constant (g : Equations) (taut : ∀ a : Assignment, g.Holds a) :
    close (g,fano) = initial g := fano_rounds_constant g taut _

theorem saturation_declines : Saturation.run fano = none := by
  have normalized : legalize fano = fano := by decide +kernel
  unfold Saturation.run
  rw [normalized]
  let g := close (seed fano,fano)
  have same : g = initial (seed fano) := fano_close_constant _ Invariance.FanoWidth.initial_taut
  have taut (a : Assignment) : g.Holds a := by
    rw [same,initial_exact]
    exact Invariance.FanoWidth.initial_taut a
  have affineSat : XORSAT.solve g = true := (XORSAT.solve_eq_true_iff _).mpr ⟨fun _ => false,taut _⟩
  have cannotAccept : fano.all (affineImplies g) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have used : ([(1,true),(2,true),(3,true)] : Clause Nat) ∈ fano := by decide +kernel
    have claimed := (affineImplies_exact _ _).mp (List.all_eq_true.mp accepted _ used)
      (fun _ => false) (taut _)
    have fails : Clause.eval (fun _ : Nat => false) [(1,true),(2,true),(3,true)] = false := by
      decide +kernel
    exact Bool.noConfusion (fails.symm.trans claimed)
  change finish fano g = none
  simp [finish,affineSat,cannotAccept]

theorem recognized_opposite_units {v : Nat} (active : v ∈ activeNames) :
    (v,false) ∈ recognize (blockFor v false) ∧ (v,true) ∈ recognize (blockFor v true) :=
  ⟨recognition_sharp active false,recognition_sharp active true⟩

theorem separates :
    ¬ fano.Satisfiable ∧ Saturation.run fano = none ∧
      ∀ v ∈ activeNames, (v,false) ∈ recognize (blockFor v false) ∧ (v,true) ∈ recognize (blockFor v true) :=
  ⟨Feedback.Pairwise.Fano.unsat_stalled.1,saturation_declines,fun _ h => recognized_opposite_units h⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks
