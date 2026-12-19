import ResidualWidthThreeRun
import ResidualUniformAutarkyNative

namespace CanonicalResidual.WidthThreeProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encInput := encPair encCNF encNat

theorem raw_poly : ComputableInPolyTime raw encInput encCNF := by
  let v := snd encCNF encNat
  have outside := PairProjection.outsideRows_poly.comp ((fst encCNF encNat).prod (v.prod v))
  have phases (b : Bool) := (AutarkyProfile.dedup_poly encRow).comp (BoundedPivot.phase_poly b)
  have cross := CrossingProjection.resolve_poly.comp ((phases false).prod (phases true))
  exact listAppend' outside (HornPair.clean_poly.comp cross)

private theorem short_poly : ComputableInPolyTime short encRow encBool :=
  unary_le' (length_list encLit) (const 3)

private theorem subsumes_poly : ComputableInPolyTime subsumes (encPair encRow encRow) encBool :=
  allWithInput (fst encRow encRow)
    (contains (fst (encPair encRow encRow) encLit).snd' (snd (encPair encRow encRow) encLit))

private theorem discard_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => discard p.1 p.2)
    (encPair encCNF encRow) encBool := by
  let ctx := encPair encCNF encRow
  let r := (fst ctx encRow).snd'
  let witness := snd ctx encRow
  have covered := bool_and' (short_poly.comp witness) (subsumes_poly.comp (witness.prod r))
  have search := anyWithInput (test := fun (p : CNF Nat × Clause Nat) w => short w && subsumes (w,p.2))
    (fst encCNF encRow) covered
  exact bool_and' (bool_not.comp (short_poly.comp (snd encCNF encRow))) search

theorem candidate_poly : ComputableInPolyTime candidate encInput encCNF := by
  have normalize := (AutarkyProfile.dedup_poly encRow).comp GuardSupport.SourceProjection.tidy_poly
  have subsumption : ComputableInPolyTime prune encCNF encCNF :=
    filterWithInput (test := fun (f : CNF Nat) r => !discard f r) (id' (encIn := encCNF)) (bool_not.comp discard_poly)
  exact subsumption.comp (normalize.comp raw_poly)

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  findWithInput (test := fun f v => accepts (f,v)) (CNF.computableInPolyTime_distinctVars encNat)
    ((computableInPolyTime_all_length_le 3).comp candidate_poly)

theorem step_poly : ComputableInPolyTime step encCNF encCNF :=
  optionElimWithInput (body := fun f v => candidate (f,v)) pick_poly id' candidate_poly

private def storageLimit (n : Nat) : Nat := n + (n + inventory n) * (12*n+7)

private theorem inventory_monotone {m n : Nat} (h : m ≤ n) : inventory m ≤ inventory n := by
  have a := Nat.add_le_add_left h 1
  have b := Nat.add_le_add_left (Nat.mul_le_mul h a) 1
  exact Nat.add_le_add_left (Nat.mul_le_mul h b) 1

private theorem storageLimit_poly : PolyBounded (fun f : CNF Nat => (encCNF f).length)
    (fun f => storageLimit (encCNF f).length) := by
  let n : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => (encCNF f).length) := .self
  let one : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun _ => 1) := .const 1
  exact n.add ((n.add (one.add (n.mul (one.add (n.mul (one.add n)))))).mul
    (((PolyBounded.const 12).mul n).add (.const 7)))

theorem rounds_storage (f : CNF Nat) (k : Nat) :
    (encCNF (step^[k] f)).length ≤ storageLimit (encCNF f).length := by
  let n := (encCNF f).length
  obtain ⟨literals,same | ⟨_,wide⟩⟩ := rounds_shape f k
  · rw [same]
    exact Nat.le_add_right ..
  · have flattenBound : f.flatten.length ≤ n := by
      simpa only [List.length_flatten] using GuardSupport.Folding.slots_le_bytes f
    have counts : (step^[k] f).length ≤ n + inventory n := (rounds_count f k).trans
      (Nat.add_le_add (length_le_length_encList encRow f) (inventory_monotone flattenBound))
    have rowSize (r : Clause Nat) (hr : r ∈ (step^[k] f)) : (encRow r).length ≤ 6*n+3 := by
      have size (l : Literal Nat) (hl : l ∈ r) : (encLit l).length ≤ n := by
        obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp (literals (List.mem_flatten.mpr ⟨r,hr,hl⟩))
        exact (length_le_encList_of_mem encLit hit).trans (length_le_encList_of_mem encRow hs)
      exact ((length_encList_le encLit r size).trans (Nat.mul_le_mul_right (2*n+1) (wide r hr))).trans_eq (by omega)
    have bits := length_encList_le encRow (step^[k] f) rowSize
    rw [show 2*(6*n+3)+1 = 12*n+7 by omega] at bits
    exact (bits.trans (Nat.mul_le_mul_right (12*n+7) counts)).trans (Nat.le_add_left ..)

theorem close_poly : ComputableInPolyTime close encCNF encCNF :=
  iterate ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat))
    id' step_poly storageLimit_poly (fun f k _ => rounds_storage f k)

def finish (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else TwoTerminal.finishBinary f

theorem finish_exact {f : CNF Nat} {b : Bool} (found : finish f = some b) : b = true ↔ f.Satisfiable := by
  cases empty : f.contains []
  · have absent : ([] : Clause Nat) ∉ f := fun h =>
      Bool.false_ne_true (empty.symm.trans (List.contains_iff_mem.mpr h))
    exact TwoTerminal.finishBinary_sound (by simpa [finish,absent] using found)
  · have yes : ([] : Clause Nat) ∈ f := List.contains_iff_mem.mp empty
    rw [finish,ite_eq_left empty] at found
    cases Option.some.inj found
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,model⟩
    simpa using (CNF.eval_eq_true_iff ..).mp model [] yes

theorem finish_poly : ComputableInPolyTime finish encCNF (encOption encBool) :=
  (contains id' (const ([] : Clause Nat))).ite (const (some false)) TwoTerminal.finishBinary_poly

def attempt (f : CNF Nat) : Option Bool :=
  if f.all short then finish (close (UniformAutarky.step f false)) else some false

theorem attempt_exact {f : CNF Nat} {b : Bool} (found : attempt f = some b) : b = true ↔ f ∈ ThreeSAT := by
  have check : f.all short = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [List.all_eq_true,short]
  by_cases wide : f.all short = true
  · rw [attempt,ite_eq_left wide] at found
    change b = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
    exact ((finish_exact found).trans ((close_sat _).trans (UniformAutarky.step_sat f false))).trans
      (and_iff_right (check.mp wide)).symm
  · rw [attempt,ite_eq_right wide] at found
    cases Option.some.inj found
    simp only [Bool.false_eq_true,false_iff]
    exact fun yes => wide (check.mpr yes.1)

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  (computableInPolyTime_all_length_le 3).ite
    (finish_poly.comp (close_poly.comp (UniformAutarky.step_poly false))) (const (some false))

def probeThree (f : CNF Nat) : Option Bool := (ContextualBinaryPivot.probeThree f).elim (attempt f) some

theorem probeThree_exact {f : CNF Nat} {b : Bool} (found : probeThree f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases previous : ContextualBinaryPivot.probeThree f with
  | none => exact attempt_exact (by simpa [probeThree,previous] using found)
  | some c =>
    have eq : c = b := by simpa [probeThree,previous] using found
    subst c
    exact ContextualBinaryPivot.probeThree_exact previous

theorem probeThree_poly : ComputableInPolyTime probeThree encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) ContextualBinaryPivot.probeThree_poly
    attempt_poly ((optionSome encBool).comp (snd encCNF encBool))

end CanonicalResidual.WidthThreeProjection

#print axioms CanonicalResidual.WidthThreeProjection.probeThree_exact
#print axioms CanonicalResidual.WidthThreeProjection.probeThree_poly
