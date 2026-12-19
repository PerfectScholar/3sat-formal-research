import ResidualCNFParityEliminationIsolatedTrianglesOccurrences
import ResidualPureSweepNative
import ResidualSinglePairPivotNative

/-! Eliminate the original variables when each remains in at most two singleton positions. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)

private theorem splitSignedCount (f : CNF Nat) (v : Nat) :
    f.flatten.count (v,false) + f.flatten.count (v,true) = f.vars.count v := by
  have flattenVars : f.vars = f.flatten.map Prod.fst := by
    simp only [CNF.vars,List.map_flatten]
  rw [flattenVars]
  suffices split : ∀ ls : List (Literal Nat),
      ls.count (v,false) + ls.count (v,true) = (ls.map Prod.fst).count v from split f.flatten
  intro ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨u,b⟩
    by_cases same : u = v
    · subst u
      cases b <;> simp only [List.count_cons,List.map_cons,Prod.mk.injEq,beq_iff_eq] <;> simp <;> omega
    · cases b <;> simp [same] <;> omega

private theorem rowCount_le_occurrences (f : CNF Nat) (l : Literal Nat) :
    SinglePairPivot.rowCount f l ≤ f.flatten.count l := by
  induction f with
  | nil => simp [SinglePairPivot.rowCount]
  | cons r rs ih =>
    simp only [SinglePairPivot.rowCount,List.countP_cons,List.flatten_cons,List.count_append] at *
    by_cases inRow : l ∈ r
    · have positive : 0 < r.count l := List.count_pos_iff.mpr inRow
      have present : r.contains l = true := List.contains_iff_mem.mpr inRow
      simp only [present,↓reduceIte]
      omega
    · have absent : r.contains l = false := Bool.eq_false_iff.mpr (fun h => inRow (List.contains_iff_mem.mp h))
      simp only [absent,Bool.false_eq_true,↓reduceIte]
      omega

private theorem mixed_count_one (f : CNF Nat) {v : Nat} (limit : f.vars.count v ≤ 2)
    (used : v ∈ (PureSweep.prepare f).vars) (b : Bool) :
    SinglePairPivot.rowCount (PureSweep.prepare f) (v,b) ≤ 1 := by
  have inclusion := PureSweep.prepare_sublist f
  have positive (sign : Bool) : 0 < f.flatten.count (v,sign) := by
    obtain ⟨r,seen,lit⟩ := PureSweep.prepare_both f v used sign
    exact List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨r,inclusion.subset seen,lit⟩)
  have total := splitSignedCount f v
  have small : f.flatten.count (v,b) ≤ 1 := by
    cases b
    · have := positive true
      omega
    · have := positive false
      omega
  exact (rowCount_le_occurrences ..).trans ((inclusion.flatten.count_le (v,b)).trans small)

def resolveTwoReads (f : CNF Nat) : CNF Nat := SinglePairPivot.prepare (PureSweep.prepare f)

theorem resolveTwoReads_sat (f : CNF Nat) : (resolveTwoReads f).Satisfiable ↔ f.Satisfiable :=
  (SinglePairPivot.prepare_sat _).trans (PureSweep.prepare_sat f)

theorem resolveTwoReads_closed (f : CNF Nat) (bound : ∀ v, f.vars.count v ≤ 2) :
    (resolveTwoReads f).vars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v used
  have seen : v ∈ (PureSweep.prepare f).vars := by
    unfold resolveTwoReads SinglePairPivot.prepare at used
    generalize (PureSweep.prepare f).length = n at used
    induction n with
    | zero => exact used
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at used
      exact ih (SinglePairPivot.reduce_vars_subset _ used)
  exact SinglePairPivot.prepare_removes _ v (mixed_count_one f (bound v) seen) used

theorem stalled_source_occurrences (f : CNF Nat) (both : PureSweep.BothSigns f)
    (stalled : SinglePairPivot.pick f = none) : ∀ v ∈ f.vars, 3 ≤ f.vars.count v := by
  intro v used
  by_contra notThree
  have small : f.vars.count v ≤ 2 := by omega
  have fixed := PureSweep.prepare_of_both both
  have alive : v ∈ (PureSweep.prepare f).vars := by rwa [fixed]
  have each (b : Bool) : SinglePairPivot.rowCount f (v,b) ≤ 1 := by
    simpa only [fixed] using mixed_count_one f small alive b
  have eligible := (SinglePairPivot.eligible_iff (f,v)).mpr fun b =>
    (SinglePairPivot.phase_le_rowCount (f,v) b).trans (each (!b))
  exact (List.find?_eq_none.mp stalled v used) eligible

def solveTwoReads (f : CNF Nat) : Bool := !(resolveTwoReads f).contains []

theorem solveTwoReads_exact (f : CNF Nat) (bound : ∀ v, f.vars.count v ≤ 2) :
    solveTwoReads f = true ↔ f.Satisfiable := by
  rw [← resolveTwoReads_sat f]
  have closed := resolveTwoReads_closed f bound
  constructor
  · intro yes
    refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases r with
    | nil => simp [solveTwoReads,used] at yes
    | cons l rest =>
      have read : l.1 ∈ (resolveTwoReads f).vars := CNF.mem_vars.mpr ⟨l::rest,used,l.2,List.mem_cons_self⟩
      simp [closed] at read
  · rintro ⟨a,yes⟩
    have emptyAbsent : [] ∉ resolveTwoReads f := by
      intro used
      have valid := (CNF.eval_eq_true_iff ..).mp yes [] used
      simp at valid
    simp [solveTwoReads,emptyAbsent]

theorem solveTwoReads_poly : ComputableInPolyTime solveTwoReads encCNF encBool := by
  have reduce := SinglePairPivot.prepare_poly.comp PureSweep.prepare_poly
  have empty := contains (id' (encIn := encCNF)) (const (encOut := BatchBinary.encRow) ([] : Clause Nat))
  exact bool_not.comp (empty.comp reduce)

theorem solveTwoReads_on_recompile (f : CNF Nat) (wide : ∀ c ∈ f, c.length ≤ 3)
    (bound : ∀ v, (sourceReads (recompile (encode f))).count v ≤ 2) :
    solveTwoReads f = true ↔ ∃ a : Assignment, parityEval (recompile (encode f)) a = true := by
  have limited (v : Nat) : f.vars.count v ≤ 2 := by
    rw [← sourceReads_recompile_encode_count f wide v]
    exact bound _
  exact (solveTwoReads_exact f limited).trans ((recompile_sat (encode_shape f wide)).trans (encode_sat f)).symm

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.resolveTwoReads_closed
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveTwoReads_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveTwoReads_on_recompile
