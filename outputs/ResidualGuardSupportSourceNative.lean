import ResidualGuardSupportSourceRun
import ResidualGuardSupportFoldingNative

namespace CanonicalResidual.GuardSupport.SourceProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encSignal := encPair encNat encBool
private abbrev encPivot := encPair encSignal encSignal
private abbrev encFold := encPair encSignal encPivot

private theorem flip_poly : ComputableInPolyTime flip encSignal encSignal :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem recover_poly : ComputableInPolyTime recover encFold encPivot := by
  let v := fst encSignal encPivot
  let ends := snd encSignal encPivot
  have check := decide_eq' ends.fst' (flip_poly.comp v)
  have compiled := v.prod (check.ite ends.snd' ends.fst')
  exact compiled.of_enc_eq (fun _ => by simp [recover])

theorem choose_poly : ComputableInPolyTime choose encCNF (encOption encPivot) := by
  have rows := (fst encCNF encNat).comp prepare_poly
  have selected := (Folding.chooseDirect_poly Folding.admissible_poly).comp rows
  exact optionMapWithInput (f := fun (_ : CNF Nat) t => recover t) selected
    (recover_poly.comp (snd encCNF encFold))

theorem project_poly : ComputableInPolyTime (fun q : CNF Nat × Pivot => project q.1 q.2)
    (encPair encCNF encPivot) encCNF := by
  let x := fst encCNF encPivot
  let p := snd encCNF encPivot
  exact Folding.fold_poly.comp (x.prod (p.fst'.prod (p.snd'.prod (flip_poly.comp p.fst'))))

theorem step_poly : ComputableInPolyTime step encCNF encCNF :=
  optionElimWithInput (body := project) choose_poly id' project_poly

theorem rounds_storage (f : CNF Nat) (k : Nat) :
    (encCNF (step^[k] f)).length ≤ (encCNF f).length * (4*(encCNF f).length+2) + (encCNF f).length := by
  obtain ⟨widths,labels⟩ := rounds_shape f k
  let n := (encCNF f).length
  have rows : (step^[k] f).length ≤ f.length := by simpa only [List.length_map] using widths.length_le
  have count : f.length ≤ n := length_le_length_encList encPorts f
  have slots : ((step^[k] f).map List.length).sum ≤ n :=
    (Folding.sum_le_of_sublist widths).trans (Folding.slots_le_bytes f)
  have mem (l : Signal) (used : l ∈ (step^[k] f).flatten) : (encSignal l).length ≤ n := by
    obtain ⟨r,inF,listed⟩ := List.mem_flatten.mp (labels used)
    exact (length_le_encList_of_mem encSignal listed).trans (length_le_encList_of_mem encPorts inF)
  exact (Folding.cnf_bytes _ n mem).trans (Nat.add_le_add (Nat.mul_le_mul_right (4*n+2) slots) (rows.trans count))

theorem close_poly : ComputableInPolyTime close encCNF encCNF := by
  have n : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => (encCNF f).length) := .self
  have bound := (n.mul (((PolyBounded.const 4).mul n).add (.const 2))).add n
  exact iterate (length_list encPorts) id' step_poly bound (fun f k _ => rounds_storage f k)

theorem tidy_poly : ComputableInPolyTime tidy encCNF encCNF :=
  HornPair.clean_poly.comp (filter (bool_not.comp HornPair.tautology_poly))

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) := by
  have binary := TwoTerminal.finishBinary_poly.comp (tidy_poly.comp close_poly)
  have width : ComputableInPolyTime (fun f : CNF Nat => f.all (fun r => decide (r.length ≤ 3))) encCNF encBool :=
    allWithInput id' (unary_le' ((length_list encSignal).comp (snd encCNF encPorts)) (const 3))
  exact width.ite binary (const (some false))

def probeThree (f : CNF Nat) : Option Bool := (Folding.probeThree f).elim (attempt f) some

theorem probeThree_exact (f : CNF Nat) {b : Bool} (found : probeThree f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases h : Folding.probeThree f with
  | none => exact attempt_exact f (by simpa only [probeThree,h,Option.elim_none] using found)
  | some c =>
    have eq : c = b := by simpa only [probeThree,h,Option.elim_some,Option.some.injEq] using found
    subst c
    exact Folding.probeThree_exact f h

theorem probeThree_poly : ComputableInPolyTime probeThree encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Folding.probeThree_poly attempt_poly ((optionSome encBool).comp (snd encCNF encBool))

end CanonicalResidual.GuardSupport.SourceProjection

#print axioms CanonicalResidual.GuardSupport.SourceProjection.probeThree_exact
#print axioms CanonicalResidual.GuardSupport.SourceProjection.probeThree_poly
