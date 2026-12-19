import ResidualContextualBinaryRun
import ResidualGuardSupportSourceNative

namespace CanonicalResidual.ContextualBinaryPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input)

private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encInput := encPair encCNF encNat
private abbrev encPhases := encList encCNF

private theorem short_poly : ComputableInPolyTime short encRow encBool :=
  unary_le' (length_list encLit) (const 2)

private theorem outside_poly : ComputableInPolyTime BoundedPivot.outsideRows encInput encCNF := by
  let name := snd encCNF encNat
  exact PairProjection.outsideRows_poly.comp ((fst encCNF encNat).prod (name.prod name))

private theorem frame_poly : ComputableInPolyTime frame encInput encCNF :=
  (filter short_poly).comp outside_poly

theorem remaining_poly : ComputableInPolyTime remaining encInput encCNF :=
  (filter (bool_not.comp short_poly)).comp outside_poly

theorem withFrame_poly (b : Bool) : ComputableInPolyTime (fun p => withFrame p b) encInput encCNF :=
  listAppend' frame_poly (BoundedPivot.phase_poly b)

theorem phases_poly : ComputableInPolyTime phases encInput encPhases :=
  cons' (withFrame_poly false) (cons' (withFrame_poly true) (const []))

theorem summary_poly : ComputableInPolyTime summary encInput (encOption encCNF) :=
  JointPhaseHull.checked_poly.comp phases_poly

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  findWithInput (test := fun f v => (summary (f,v)).isSome)
    (CNF.computableInPolyTime_distinctVars encNat) (optionIsSome summary_poly)

theorem applyPivot_poly : ComputableInPolyTime applyPivot encInput encCNF :=
  optionElimWithInput (body := output) summary_poly (fst encCNF encNat)
    (listAppend' (remaining_poly.comp (fst encInput encCNF)) (snd encInput encCNF))

theorem step_poly : ComputableInPolyTime step encCNF encCNF :=
  optionElimWithInput (body := fun f v => applyPivot (f,v)) pick_poly id' applyPivot_poly

private def storageLimit (n : Nat) : Nat := (n + (1 + n + n ^ 2)) * (8*n+5)

private theorem storageLimit_poly : PolyBounded (fun f : CNF Nat => (encCNF f).length)
    (fun f => storageLimit (encCNF f).length) := by
  let n : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => (encCNF f).length) := .self
  simpa only [storageLimit,pow_two] using
    (n.add (((PolyBounded.const 1).add n).add (n.mul n))).mul (((PolyBounded.const 8).mul n).add (.const 5))

theorem rounds_storage (f : CNF Nat) (k : Nat) :
    (encCNF (step^[k] f)).length ≤ storageLimit (encCNF f).length := by
  let n := (encCNF f).length
  obtain ⟨labels,long,count⟩ := rounds_shape f k
  have flat : f.flatten.length ≤ n := by
    simpa [List.length_flatten] using GuardSupport.Folding.slots_le_bytes f
  have countBound := count.trans (Nat.add_le_add (length_le_length_encList encRow f)
    (Nat.add_le_add (Nat.add_le_add_left flat 1) (Nat.pow_le_pow_left flat 2)))
  have width (r : Clause Nat) (hr : r ∈ (step^[k] f)) : (encRow r).length ≤ 4*n+2 := by
    by_cases small : r.length ≤ 2
    · have size (l : Literal Nat) (hl : l ∈ r) : (encLit l).length ≤ n := by
        obtain ⟨old,used,seen⟩ := List.mem_flatten.mp (labels (List.mem_flatten.mpr ⟨r,hr,hl⟩))
        exact (length_le_encList_of_mem encLit seen).trans (length_le_encList_of_mem encRow used)
      have cap := (length_encList_le encLit r size).trans (Nat.mul_le_mul_right (2*n+1) small)
      exact cap.trans_eq (by omega)
    · have current : r ∈ ((step^[k] f).filter (fun row => !short row)) := List.mem_filter.mpr ⟨hr,by simp [short,small]⟩
      have old : r ∈ f := (List.mem_filter.mp (long.subset current)).1
      have size : (encRow r).length ≤ n := length_le_encList_of_mem encRow old
      omega
  have encSize := length_encList_le encRow (step^[k] f) width
  have total : (step^[k] f).length * (8*n+5) ≤ (n + (1 + n + n^2)) * (8*n+5) :=
    Nat.mul_le_mul_right (8*n+5) countBound
  rw [show 2*(4*n+2)+1 = 8*n+5 by omega] at encSize
  exact encSize.trans total

theorem iterateLike_poly {next : CNF Nat → CNF Nat} (same : next = step)
    (native : ComputableInPolyTime next encCNF encCNF) :
    ComputableInPolyTime (fun f => next^[f.distinctVars.length] f) encCNF encCNF :=
  iterate ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat))
    id' native storageLimit_poly (fun f k _ => by simpa only [same] using rounds_storage f k)

theorem close_poly : ComputableInPolyTime close encCNF encCNF :=
  iterateLike_poly rfl step_poly

def attempt (f : CNF Nat) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 3)) then TwoTerminal.finishBinary (close f) else some false

theorem attempt_exact {f : CNF Nat} {b : Bool} (found : attempt f = some b) : b = true ↔ f ∈ ThreeSAT := by
  have check : f.all (fun r => decide (r.length ≤ 3)) = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
    simp [List.all_eq_true]
  by_cases wide : f.all (fun r => decide (r.length ≤ 3)) = true
  · rw [attempt,ite_eq_left wide] at found
    change b = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
    exact (TwoTerminal.finishBinary_sound found).trans ((close_sat f).trans (and_iff_right (check.mp wide)).symm)
  · rw [attempt,ite_eq_right wide] at found
    cases Option.some.inj found
    simp only [Bool.false_eq_true,false_iff]
    exact fun yes => wide (check.mpr yes.1)

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  (computableInPolyTime_all_length_le 3).ite (TwoTerminal.finishBinary_poly.comp close_poly) (const (some false))

def probeThree (f : CNF Nat) : Option Bool := (GuardSupport.SourceProjection.probeThree f).elim (attempt f) some

theorem probeThree_exact {f : CNF Nat} {b : Bool} (found : probeThree f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases h : GuardSupport.SourceProjection.probeThree f with
  | none => exact attempt_exact (by simpa only [probeThree,h,Option.elim_none] using found)
  | some c =>
    have eq : c = b := by simpa only [probeThree,h,Option.elim_some,Option.some.injEq] using found
    subst c
    exact GuardSupport.SourceProjection.probeThree_exact f h

theorem probeThree_poly : ComputableInPolyTime probeThree encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    GuardSupport.SourceProjection.probeThree_poly attempt_poly ((optionSome encBool).comp (snd encCNF encBool))

end CanonicalResidual.ContextualBinaryPivot

#print axioms CanonicalResidual.ContextualBinaryPivot.probeThree_exact
#print axioms CanonicalResidual.ContextualBinaryPivot.probeThree_poly
