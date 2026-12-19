import ModThreeCoordinateMasks
import ResidualImplicationSyndromeScaffoldDifferencesNative

namespace CanonicalResidual.ModThreeDense.CoordinateMasks

open Signatures
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
  (basis basis_width basis_value)

set_option maxHeartbeats 1700000
set_option maxRecDepth 15500

def coordinates (n : Nat) (ps : Trace) : System :=
  (List.range n).map fun i => signature ps (basis n i)

private theorem coordinates_width (n : Nat) (sys : System) : Width n (coordinates n (trace n sys)) := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rw [signature_exact,normal_length,trace_length]

def BooleanSat (q : Input) : Prop :=
  ∃ a : List F,a.length = q.width ∧ Holds q.rows a ∧ ∀ x ∈ a,x ≠ 2

theorem coordinateValues_exact {q : Input} (width : Width q.width q.rows)
    (feasible : Satisfiable q.width q.rows) :
    (∃ seed : List F,seed.length = q.width ∧
        ∀ r ∈ coordinates q.width (trace q.width q.rows),value r seed ≠ 2) ↔ BooleanSat q := by
  constructor
  · rintro ⟨seed,hlen,valid⟩
    obtain ⟨a,len,model,free⟩ := choose_free width feasible hlen
    refine ⟨a,len,model,?_⟩
    intro x used
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp used
    obtain ⟨bound,item⟩ := List.getElem?_eq_some_iff.mp atI
    let row := signature (trace q.width q.rows) (basis q.width i)
    have hasRow : row ∈ coordinates q.width (trace q.width q.rows) :=
      List.mem_map_of_mem (List.mem_range.mpr (len ▸ bound))
    have evaluates : value row a = x := by
      change value (signature _ _) a = x
      rw [signature_exact,normal_value width (basis_width ..) len model,← len,basis_value a i bound,item]
    have same : value row seed = value row a := by
      dsimp [row]
      rw [signature_exact,normal_mask (trace q.width q.rows) (basis q.width i) seed,← free,← normal_mask]
    rw [← evaluates,← same]
    exact valid row hasRow
  · rintro ⟨a,len,model,bits⟩
    refine ⟨a,len,?_⟩
    intro r hr
    obtain ⟨i,used,rfl⟩ := List.mem_map.mp hr
    have fit : i < a.length := len.symm ▸ List.mem_range.mp used
    rw [signature_exact,normal_value width (basis_width ..) len model,← len,basis_value a i fit]
    exact bits a[i] (List.getElem_mem fit)

def solve (q : Input) : Option Bool :=
  if checks q then (Signatures.prepare q).elim (some false) (fun ps => run q.width (coordinates q.width ps))
  else none

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ BooleanSat q := by
  unfold solve at hit
  split at hit
  · rename_i checked
    have width : Width q.width q.rows := by
      simpa only [checks,Width,List.all_eq_true,beq_iff_eq] using checked
    rw [prepare_exact q width] at hit
    by_cases live : decide q = true
    · have yes : Satisfiable q.width q.rows := ((decide_exact q).mp live).2
      have step : run q.width (coordinates q.width (trace q.width q.rows)) = some b := by
        simpa only [ite_eq_left live,Option.elim_some] using hit
      exact (run_exact (coordinates_width q.width q.rows) step).trans (coordinateValues_exact width yes)
    · have off : ¬ Satisfiable q.width q.rows := fun model => live ((decide_exact q).mpr ⟨width,model⟩)
      have eq : false = b := by simpa only [ite_eq_right live,Option.elim_none,Option.some.injEq] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,len,model,_⟩ => off ⟨a,len,model⟩)
  · simp at hit

end CanonicalResidual.ModThreeDense.CoordinateMasks

