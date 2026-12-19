import ResidualCNFParityEliminationIsolatedTrianglesTwoReads
import Mathlib.Data.List.Perm.Subperm

/-! Close pure-literal sweeps and single-pair resolution without branching. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private theorem pivot_eq_of_length (f : CNF Nat) (same : (SinglePairPivot.reduce f).length = f.length) :
    SinglePairPivot.reduce f = f := by
  cases found : SinglePairPivot.pick f with
  | none => simp [SinglePairPivot.reduce,found]
  | some v =>
    have valid : SinglePairPivot.eligible (f,v) = true :=
      List.find?_some (p := fun u => SinglePairPivot.eligible (f,u)) found
    have active : v ∈ f.vars := List.mem_of_find?_eq_some found
    have fewer := SinglePairPivot.output_decreases (f,v) valid active
    rw [SinglePairPivot.reduce,found] at same
    exact (fewer.ne same).elim

private theorem pivot_iteration (f : CNF Nat) (n : Nat) :
    let g := SinglePairPivot.reduce^[n] f
    g.length ≤ f.length ∧ (encCNF g).length ≤ (encCNF f).length ∧ g.flatten.Subperm f.flatten ∧
      (g.length = f.length → g = f) := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl,List.Subperm.refl _,fun _ => rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    let g := SinglePairPivot.reduce^[n] f
    have rows := SinglePairPivot.reduce_rows g
    refine ⟨rows.trans ih.1,(SinglePairPivot.reduce_encoding g).trans ih.2.1,
      (SinglePairPivot.reduce_flatten g).trans ih.2.2.1,?_⟩
    intro same
    have count : g.length = f.length := le_antisymm ih.1 (same ▸ rows)
    exact (pivot_eq_of_length g (same.trans count.symm)).trans (ih.2.2.2 count)

theorem stage_size (f : CNF Nat) :
    (resolveTwoReads f).length ≤ f.length ∧ (encCNF (resolveTwoReads f)).length ≤ (encCNF f).length ∧
      (resolveTwoReads f).flatten.Subperm f.flatten := by
  let g := PureSweep.prepare f
  have sub := PureSweep.prepare_sublist f
  have phases := pivot_iteration g g.length
  exact ⟨phases.1.trans sub.length_le,phases.2.1.trans (length_encList_sublist BatchBinary.encRow sub),
    phases.2.2.1.trans sub.flatten.subperm⟩

private theorem pure_fixed_of_stage_length (f : CNF Nat) (same : (resolveTwoReads f).length = f.length) :
    PureSweep.prepare f = f := by
  let g := PureSweep.prepare f
  have small := (pivot_iteration g g.length).1
  change (resolveTwoReads f).length ≤ g.length at small
  have sub := PureSweep.prepare_sublist f
  exact sub.eq_of_length (le_antisymm sub.length_le (same ▸ small))

theorem stage_eq_of_length (f : CNF Nat) (same : (resolveTwoReads f).length = f.length) : resolveTwoReads f = f := by
  have pure := pure_fixed_of_stage_length f same
  have count : (SinglePairPivot.prepare f).length = f.length := by simpa only [resolveTwoReads,pure] using same
  rw [resolveTwoReads,pure]
  exact (pivot_iteration f f.length).2.2.2 count

theorem stage_fixed_conditions {f : CNF Nat} (fixed : resolveTwoReads f = f) :
    PureSweep.BothSigns f ∧ SinglePairPivot.pick f = none := by
  have pure := pure_fixed_of_stage_length f (congrArg List.length fixed)
  have both := PureSweep.prepare_both f
  rw [pure] at both
  have none : SinglePairPivot.pick (resolveTwoReads f) = none := SinglePairPivot.prepare_fixed _
  exact ⟨both,fixed ▸ none⟩

def settleSource (f : CNF Nat) : CNF Nat := resolveTwoReads^[f.length] f

private theorem settles (f : CNF Nat) (n : Nat) (enough : f.length ≤ n) :
    resolveTwoReads (resolveTwoReads^[n] f) = resolveTwoReads^[n] f := by
  induction n generalizing f with
  | zero =>
    have empty : f = [] := List.length_eq_zero_iff.mp (by omega)
    subst f
    rfl
  | succ n ih =>
    by_cases fixed : resolveTwoReads f = f
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      have fewer : (resolveTwoReads f).length < f.length :=
        lt_of_le_of_ne (stage_size f).1 (fun h => fixed (stage_eq_of_length f h))
      exact ih _ (by omega)

theorem settleSource_fixed (f : CNF Nat) : resolveTwoReads (settleSource f) = settleSource f :=
  settles f f.length le_rfl

theorem settleSource_sat (f : CNF Nat) : (settleSource f).Satisfiable ↔ f.Satisfiable := by
  unfold settleSource
  generalize f.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',resolveTwoReads_sat,ih]

theorem settleSource_literals (f : CNF Nat) : (settleSource f).flatten.Subperm f.flatten := by
  unfold settleSource
  generalize f.length = n
  induction n with
  | zero => exact List.Subperm.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (stage_size _).2.2.trans ih

theorem settleSource_occurrences (f : CNF Nat) :
    ∀ v ∈ (settleSource f).vars, 3 ≤ (settleSource f).vars.count v := by
  have status := stage_fixed_conditions (settleSource_fixed f)
  exact stalled_source_occurrences _ status.1 status.2

theorem settleSource_count_le (f : CNF Nat) (v : Nat) : (settleSource f).vars.count v ≤ f.vars.count v := by
  have names (g : CNF Nat) : g.vars = g.flatten.map Prod.fst := by simp only [CNF.vars,List.map_flatten]
  rw [names (settleSource f),names f]
  obtain ⟨ls,swapped,present⟩ := settleSource_literals f
  have sub : ((settleSource f).flatten.map Prod.fst).Subperm (f.flatten.map Prod.fst) :=
    ⟨ls.map Prod.fst,swapped.map _,present.map _⟩
  exact List.subperm_iff_count.mp sub v

theorem settleSource_closes_two (f : CNF Nat) (cap : ∀ v, f.vars.count v ≤ 2) : (settleSource f).vars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v used
  have upper := (settleSource_count_le f v).trans (cap v)
  have lower := settleSource_occurrences f v used
  omega

theorem settleSource_poly : ComputableInPolyTime settleSource encCNF encCNF := by
  have step : ComputableInPolyTime resolveTwoReads encCNF encCNF := SinglePairPivot.prepare_poly.comp PureSweep.prepare_poly
  exact (iterate_spec (length_list BatchBinary.encRow) id' step
    (fun f _ g => (encCNF g).length ≤ (encCNF f).length) (fun _ => le_rfl)
    (fun _ _ g _ budget => (stage_size g).2.1.trans budget) PolyBounded.self (fun _ _ _ _ h => h)).1

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.settleSource_sat
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.settleSource_occurrences
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.settleSource_poly
