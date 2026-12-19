import ResidualColourPaletteBoundaryGateWitnessSemanticRoots

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build conflict_exact)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)
open Support (Scope Setup)

namespace PairTest
export CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Pair
  (incompatible incompatible_iff incompatible_poly)
end PairTest

set_option maxRecDepth 6500
set_option maxHeartbeats 1820000

def solveWith (q : Prepared) : Option Bool :=
  let rows := q.2.2
  if rows.isEmpty then some true
  else if rows.length ≤ 2 then
    let first := rows.getD 0 []
    let second := rows.getD 1 first
    some (!(PairTest.incompatible (q.2.1,first,second)))
  else Roots.solveFolded (q.1 ++ rows)

private theorem pair_exact {b : CNF Nat} (thin : Binary b) (d e : Clause Nat) :
    (!PairTest.incompatible (build b,d,e)) = true ↔ (b ++ [d,e]).Satisfiable := by
  classical
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr (PairTest.incompatible_iff thin d e)).trans not_not

private theorem duplicate_sat (b : CNF Nat) (d : Clause Nat) :
    (b ++ [d,d]).Satisfiable ↔ (b ++ [d]).Satisfiable := by
  simp [CNF.Satisfiable,CNF.eval_append,CNF.eval_cons]

theorem solve_with_exact {b rows : CNF Nat} (thin : Binary b) (live : b.Satisfiable)
    {answer : Bool} (hit : solveWith (b,build b,rows) = some answer) :
    answer = true ↔ (b ++ rows).Satisfiable := by
  rcases rows with _ | ⟨d,_ | ⟨e,tail⟩⟩
  · have result : true = answer := by simpa [solveWith] using hit
    exact iff_of_true result.symm (by simpa using live)
  · have result : (!PairTest.incompatible (build b,d,d)) = answer := by simpa [solveWith] using hit
    rw [← result]
    exact (pair_exact thin d d).trans (duplicate_sat b d)
  · cases tail with
    | nil =>
      have result : (!PairTest.incompatible (build b,d,e)) = answer := by simpa [solveWith] using hit
      rw [← result]
      exact pair_exact thin d e
    | cons r rs =>
      exact Roots.solve_folded_exact (by simpa [solveWith] using hit)

theorem solve_with_total {b rows : CNF Nat} (small : rows.length ≤ 2) :
    (solveWith (b,build b,rows)).isSome = true := by
  simp only [solveWith,small,ite_true]
  split <;> rfl

def solve (s : Scope) : Option Bool := solveWith (prepare s)

theorem solve_exact {s : Scope} {answer : Bool} (hit : solve s = some answer) :
    answer = true ↔ WitnessSplit.Covered s.1 s.2 := by
  have live : (binary s).Satisfiable := ⟨fun _ => false,compiled_zero _⟩
  exact (solve_with_exact (compiled_binary _) live hit).trans (fold_exact s)

theorem solve_total {s : Scope} (small : (required s).length ≤ 2) : (solve s).isSome = true := by
  apply solve_with_total (b := binary s) (rows := (required s).map demand)
  simpa using small

def foldPrepared (q : Bool × Setup) : CNF Nat :=
  if q.1 then [[]] else fold (Roots.preparedScope q)

def foldCNF (f : CNF Nat) : CNF Nat := foldPrepared (WitnessSplit.prepare f)

def attempt (q : Bool × Setup) : Option Bool :=
  if q.1 then some false else solve (Roots.preparedScope q)

def run (f : CNF Nat) : Option Bool :=
  (attempt (WitnessSplit.prepare f)).orElse (fun _ => Roots.run f)

private theorem board_flag (f : CNF Nat) : (WitnessSplit.prepare f).1 = true ↔ ¬ (Cones.board f).Satisfiable :=
  conflict_exact (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

private theorem scope_exact {f : CNF Nat} (live : (Cones.board f).Satisfiable) :
    WitnessSplit.Covered (Roots.preparedScope (WitnessSplit.prepare f)).1 (Roots.preparedScope (WitnessSplit.prepare f)).2
      ↔ f.Satisfiable := by
  rw [WitnessSplit.decomposition_exact f]
  exact (Roots.whole_covered _).trans (and_iff_right live).symm

theorem foldCNF_exact (f : CNF Nat) : (foldCNF f).Satisfiable ↔ f.Satisfiable := by
  classical
  by_cases closed : (WitnessSplit.prepare f).1 = true
  · have no := (board_flag f).mp closed
    have route : foldCNF f = [[]] := by simp [foldCNF,foldPrepared,closed]
    rw [route,WitnessSplit.decomposition_exact f]
    refine iff_of_false ?_ (fun h => no h.1)
    rintro ⟨a,ha⟩
    simp [CNF.eval_cons] at ha
  · have live : (Cones.board f).Satisfiable := not_not.mp (fun h => closed ((board_flag f).mpr h))
    have route : foldCNF f = fold (Roots.preparedScope (WitnessSplit.prepare f)) := by simp [foldCNF,foldPrepared,closed]
    rw [route,fold_exact]
    exact scope_exact live

theorem foldCNF_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ foldCNF f,r.length ≤ 3 := by
  intro r hr
  unfold foldCNF foldPrepared at hr
  split at hr
  · obtain rfl := List.mem_singleton.mp hr
    decide
  · apply fold_width _ r hr
    intro d hd
    change d ∈ WitnessSplit.trim (WitnessSplit.prepare f).2.1 at hd
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hd
    have h : old ∈ Cones.wide f := used
    exact (List.length_filter_le ..).trans (width old (List.mem_filter.mp h).1)

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt (WitnessSplit.prepare f) = some b) :
    b = true ↔ f.Satisfiable := by
  classical
  by_cases closed : (WitnessSplit.prepare f).1 = true
  · have result : false = b := by simpa [attempt,closed] using hit
    rw [← result,WitnessSplit.decomposition_exact f]
    exact iff_of_false (by decide) (fun h => (board_flag f).mp closed h.1)
  · have live : (Cones.board f).Satisfiable := not_not.mp (fun no => closed ((board_flag f).mpr no))
    exact (solve_exact (by simpa [attempt,closed] using hit)).trans (scope_exact live)

theorem attempt_total_of_requirements {f : CNF Nat}
    (small : (required (Roots.preparedScope (WitnessSplit.prepare f))).length ≤ 2) :
    (attempt (WitnessSplit.prepare f)).isSome = true := by
  unfold attempt
  split
  · rfl
  · exact solve_total small

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_sound
    (fun _ seen => attempt_exact seen) (fun _ seen => Roots.run_exact seen) hit

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic
