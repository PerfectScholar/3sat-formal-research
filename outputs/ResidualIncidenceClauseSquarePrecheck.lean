import ResidualIncidenceClauseSquareNative
import ResidualModeProjectionNativeSolveBinary

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1250000
attribute [local irreducible] ComputableInPolyTime

def cleanTernary (r : Clause Nat) : Bool :=
  if r.length == 3 then (localVars r).length == 3 else false

theorem clean_ternary_exact (r : Clause Nat) :
    cleanTernary r = true ↔ r.length = 3 ∧ (r.map Prod.fst).Nodup := by
  constructor
  · intro h
    by_cases three : r.length = 3
    · have count : (localVars r).length = 3 := by simpa [cleanTernary,three] using h
      have unchanged := (List.dedup_sublist (r.map Prod.fst)).eq_of_length
        (show (localVars r).length = (r.map Prod.fst).length by rw [count,List.length_map,three])
      exact ⟨three,List.dedup_eq_self.mp unchanged⟩
    · simp [cleanTernary,three] at h
  · rintro ⟨length,clean⟩
    simp [cleanTernary,length,localVars,List.dedup_eq_self.mpr clean]

def hasCleanTernary (f : CNF Nat) : Bool := f.any cleanTernary

theorem precheck_refuses {f : CNF Nat} (hit : hasCleanTernary f = true) :
    solveSquareInput (build f) = none := by
  obtain ⟨r,used,shape⟩ := List.any_eq_true.mp hit
  obtain ⟨i,position⟩ := List.mem_iff_getElem?.mp used
  have indexed : (r,i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr position
  obtain ⟨length,clean⟩ := (clean_ternary_exact r).mp shape
  exact abstains_at_ternary indexed length clean

def guardedSolve (f : CNF Nat) : Option Bool :=
  if hasCleanTernary f then none else solveSquareInput (build f)

theorem guarded_exact (f : CNF Nat) : guardedSolve f = solveSquareInput (build f) := by
  unfold guardedSolve
  split
  · next h => exact (precheck_refuses h).symm
  · rfl

theorem hard_inputs_prechecked (f : CNF Nat) : hasCleanTernary (hardSource f) = true := by
  obtain ⟨r,found⟩ := List.exists_mem_of_ne_nil _ (hard_source_nonempty f)
  exact List.any_eq_true.mpr ⟨r,found,(clean_ternary_exact r).mpr (hard_source_clean f r found)⟩

private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev N := encNat

private theorem clean_ternary_poly : ComputableInPolyTime cleanTernary R B := by
  let size := length_list L
  let names := (AutarkyProfile.dedup_poly N).comp (map (fst N B))
  let uniqueCount := (length_list N).comp names
  exact (beq size (const 3)).ite (beq uniqueCount (const 3)) (const false)

theorem precheck_poly : ComputableInPolyTime hasCleanTernary encCNF encBool :=
  anyWithInput id' (clean_ternary_poly.comp (snd encCNF R))

attribute [local irreducible] hasCleanTernary build solveSquareInput in
theorem guarded_poly : ComputableInPolyTime guardedSolve encCNF (encOption encBool) :=
  precheck_poly.ite (const none) (solve_squared_poly.comp build_poly)

#print axioms precheck_refuses
#print axioms guarded_exact
#print axioms hard_inputs_prechecked
#print axioms precheck_poly
#print axioms guarded_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
