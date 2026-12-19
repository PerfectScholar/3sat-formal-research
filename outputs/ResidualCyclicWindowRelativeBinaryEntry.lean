import ResidualCyclicWindowRelativeBinaryNative
import ResidualCyclicWindowProjectedAffineEntry

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

private abbrev F := encCNF
private abbrev O := encOption encBool

def sourceFormula (projected : Bool) (f : Formula) : Formula :=
  if projected then DegreeTwoBatch.settle f else f

def sourceBoard (projected : Bool) (f : Formula) : ScopeConsistency.Tables :=
  if projected then ProjectedScopeBoard.board f else ScopeConsistency.tables f

theorem sourceBoard_sound (projected : Bool) {f : Formula} (width : ∀ r ∈ f,r.length ≤ 3) :
    ProjectedAffine.Small (sourceBoard projected f) ∧
      ((∃ a,ScopeConsistency.Models (sourceBoard projected f) a) ↔ f.Satisfiable) := by
  cases projected
  · exact ⟨SameScopeTrim.BinaryClosure.tables_small width,exists_congr (ScopeConsistency.tables_exact width)⟩
  · refine ⟨ProjectedScopeBoard.board_small width,?_⟩
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨c,_,hc⟩ := (ProjectedScopeBoard.board_exact width a).mp model
      exact ⟨c,hc⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,(ProjectedScopeBoard.board_exact width a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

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

theorem solve_retains {f : Formula} {b : Bool} (old : ProjectedAffine.solve f = some b) :
    solve f = some b := by simp [solve,old]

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

theorem relativeFirst_retains {d : Nat} {q : CopyQuery} {b : Bool}
    (old : ProjectedAffine.affineFirst d q = some b) : relativeFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : solve (wireQuotient q) with
    | none =>
      cases oldFast : ProjectedAffine.solve (wireQuotient q) with
      | none => simpa [relativeFirst,ProjectedAffine.affineFirst,distinct,fast,oldFast] using old
      | some _ =>
        have clash := (solve_retains oldFast).symm.trans fast
        cases clash
    | some c =>
      have found : relativeFirst d q = some c := by simp [relativeFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((relativeFirst_exact found).trans
        (ProjectedAffine.affineFirst_exact old).symm)
      exact same ▸ found
  · simp [ProjectedAffine.affineFirst,distinct] at old

#print axioms tryBoard_exact
#print axioms tryBoard_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms relativeFirst_exact
#print axioms relativeFirst_poly
#print axioms relativeFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary
