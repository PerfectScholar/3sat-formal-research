import ResidualCyclicWindowRelativeBinaryDeferredNative
import ResidualCyclicWindowRelativeBinaryEntry

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open RelativeBinary (sourceFormula sourceBoard sourceBoard_sound)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2300000

private abbrev F := encCNF
private abbrev O := encOption encBool

def tryBoard (projected : Bool) (f : Formula) : Option Bool :=
  let input := sourceFormula projected f
  if input.all (fun r => decide (r.length ≤ 3)) then solveTables (sourceBoard projected input) else none

theorem tryBoard_exact {projected : Bool} {f : Formula} {b : Bool}
    (out : tryBoard projected f = some b) : b = true ↔ f.Satisfiable := by
  dsimp only [tryBoard] at out
  split at out
  · rename_i narrow
    have facts := sourceBoard_sound projected (fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow r hr))
    have reduction : (sourceFormula projected f).Satisfiable ↔ f.Satisfiable := by
      cases projected
      · rfl
      · exact DegreeTwoBatch.settle_sat f
    exact ((solveTables_exact facts.1 out).trans facts.2).trans reduction
  · contradiction

theorem tryBoard_retains {projected : Bool} {f : Formula} {b : Bool}
    (old : RelativeBinary.tryBoard projected f = some b) : tryBoard projected f = some b := by
  dsimp only [RelativeBinary.tryBoard] at old
  dsimp only [tryBoard]
  split at old <;> split <;> try contradiction
  exact finish_retains old

attribute [local irreducible] solveTables ProjectedScopeBoard.board ScopeConsistency.tables DegreeTwoBatch.settle in
theorem tryBoard_poly (projected : Bool) : ComputableInPolyTime (tryBoard projected) F O := by
  let width := computableInPolyTime_all_length_le 3
  cases projected
  · exact width.ite (solveTables_poly.comp ScopeConsistency.tables_poly) (const none)
  · exact (width.ite (solveTables_poly.comp ProjectedScopeBoard.board_poly) (const none)).comp
      DegreeTwoBatch.settle_poly

def solve (f : Formula) : Option Bool :=
  (ProjectedAffine.solve f).orElse (fun _ => (tryBoard false f).orElse (fun _ => tryBoard true f))

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ => ProjectedAffine.solve_exact)
    (fun _ => orElse_sound (fun _ => tryBoard_exact) (fun _ => tryBoard_exact)) out

private theorem retainOrElse {a a' b b' : Option Bool} {v : Bool} (goal : Prop)
    (exactA : ∀ c, a' = some c → (c = true ↔ goal))
    (exactB : v = true ↔ goal)
    (first : ∀ c, a = some c → a' = some c)
    (last : b = some v → b' = some v)
    (old : a.orElse (fun _ => b) = some v) :
    a'.orElse (fun _ => b') = some v := by
  cases a' with
  | none =>
    cases h : a with
    | none => simpa using last (by simpa [h] using old)
    | some c => cases first c h
  | some c =>
    have eq : c = v := Bool.eq_iff_iff.mpr ((exactA c rfl).trans exactB.symm)
    simp only [Option.orElse_some,eq]

theorem solve_retains {f : Formula} {b : Bool} (old : RelativeBinary.solve f = some b) : solve f = some b := by
  have valid := RelativeBinary.solve_exact old
  cases earliest : ProjectedAffine.solve f with
  | some c => simpa [RelativeBinary.solve,solve,earliest] using old
  | none =>
    simpa only [solve,earliest,Option.orElse_none] using
      retainOrElse f.Satisfiable (fun _ => tryBoard_exact (projected := false) (f := f))
        valid (fun _ => tryBoard_retains (projected := false) (f := f))
        (tryBoard_retains (projected := true) (f := f))
        (by simpa only [RelativeBinary.solve,earliest,Option.orElse_none] using old)

attribute [local irreducible] ProjectedAffine.solve tryBoard in
theorem solve_poly : ComputableInPolyTime solve F O :=
  orElse_poly ProjectedAffine.solve_poly (orElse_poly (tryBoard_poly false) (tryBoard_poly true))

def relativeFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (solve (wireQuotient q)).orElse (fun _ => ProjectedScopeBoard.projectionFirst d q)
  else none

theorem relativeFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : relativeFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold relativeFirst at out
  split at out
  · rename_i distinct
    exact orElse_sound (fun _ h => (solve_exact h).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
      (fun _ => ProjectedScopeBoard.projectionFirst_exact) out
  · contradiction

attribute [local irreducible] solve ProjectedScopeBoard.projectionFirst in
theorem relativeFirst_poly (d : Nat) : ComputableInPolyTime (relativeFirst d) encCopyQuery O :=
  wireDistinct_poly.ite
    (orElse_poly (solve_poly.comp wireQuotient_poly) (ProjectedScopeBoard.projectionFirst_poly d)) (const none)

#print axioms tryBoard_exact
#print axioms tryBoard_retains
#print axioms solve_retains
#print axioms solve_poly
#print axioms relativeFirst_exact
#print axioms relativeFirst_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.Deferred
