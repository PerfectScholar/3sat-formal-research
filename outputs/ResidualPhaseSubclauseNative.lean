import ResidualPhaseSubclauseRun
import ResidualConsequenceClosureNative

namespace CanonicalResidual.PhaseSubclause

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input)
open WidthThreeProjection (short inventory)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encInput := encPair encCNF encNat
private abbrev encTables := encPair encCNF encCNF
private abbrev encQuery := encPair encInput encCNF

private theorem short_poly : ComputableInPolyTime short encRow encBool :=
  unary_le' (length_list encLit) (const 3)

theorem table_poly : ComputableInPolyTime (fun p : Clause Nat × CNF Nat => table p.1 p.2)
    (encPair encRow encCNF) encCNF := by
  let ctx := encPair encRow encCNF
  have rows := (ConsequenceClosure.shortWords_poly encLit 2).comp (fst encRow encCNF)
  let current := snd ctx encRow
  have check := JointPivot.implies_poly.comp ((fst ctx encRow).snd'.prod (cons' current (const [])))
  exact filterWithInput (test := fun (p : Clause Nat × CNF Nat) q => JointPivot.implies (p.2,[q])) rows check

private theorem alphabet_poly : ComputableInPolyTime alphabet encCNF encRow := by
  have wide := filter (bool_not.comp short_poly)
  exact (AutarkyProfile.dedup_poly encLit).comp ((flatten encLit).comp wide)

theorem signatures_poly : ComputableInPolyTime signatures encQuery encTables := by
  let fs := ContextualBinaryPivot.phases_poly.comp (fst encInput encCNF)
  let ls := alphabet_poly.comp (snd encInput encCNF)
  let first := (headD (encA := encCNF) ([] : CNF Nat)).comp fs
  let second := (headD (encA := encCNF) ([] : CNF Nat)).comp ((tail (encA := encCNF)).comp fs)
  exact (table_poly.comp (ls.prod first)).prod (table_poly.comp (ls.prod second))

private theorem subsumes_poly : ComputableInPolyTime WidthThreeProjection.subsumes (encPair encRow encRow) encBool :=
  allWithInput (fst encRow encRow)
    (contains (fst (encPair encRow encRow) encLit).snd' (snd (encPair encRow encRow) encLit))

private theorem witnesses_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => witnesses p.1 p.2)
    (encPair encCNF encRow) encBool := by
  let ctx := encPair encCNF encRow
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) w => WidthThreeProjection.subsumes (w,p.2))
    (fst encCNF encRow) (subsumes_poly.comp ((snd ctx encRow).prod (fst ctx encRow).snd'))

private theorem removeLiteral_poly : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => removeLiteral p.1 p.2)
    (encPair encRow encLit) encRow := by
  let ctx := encPair encRow encLit
  have eq := beq (snd ctx encLit) (fst ctx encLit).snd'
  exact filterWithInput (test := fun (p : Clause Nat × Literal Nat) w => w != p.2)
    (fst encRow encLit) (bool_not.comp eq)

private abbrev encRowQuery := encPair encTables encRow

private theorem canRemove_poly : ComputableInPolyTime
    (fun p : (Tables × Clause Nat) × Literal Nat => canRemove p.1.1 p.1.2 p.2)
    (encPair encRowQuery encLit) encBool := by
  let pair := fst encRowQuery encLit
  let tables := pair.fst'
  have shorter := removeLiteral_poly.comp (pair.snd'.prod (snd encRowQuery encLit))
  exact bool_and' (short_poly.comp shorter) (bool_and'
    (witnesses_poly.comp (tables.fst'.prod shorter)) (witnesses_poly.comp (tables.snd'.prod shorter)))

theorem shorten_poly : ComputableInPolyTime (fun p : Tables × Clause Nat => shorten p.1 p.2) encRowQuery encRow := by
  let row := snd encTables encRow
  have find := findWithInput (test := fun (p : Tables × Clause Nat) l => canRemove p.1 p.2 l) row canRemove_poly
  have selected := optionElimWithInput (body := fun (p : Tables × Clause Nat) l => removeLiteral p.2 l)
    find row (removeLiteral_poly.comp ((fst encRowQuery encLit).snd'.prod (snd encRowQuery encLit)))
  exact (short_poly.comp row).ite row selected

theorem patch_poly : ComputableInPolyTime (fun p : Input × CNF Nat => patch p.1 p.2) encQuery encCNF := by
  let encStored := encPair encTables encCNF
  let g := snd encInput encCNF
  have mapped : ComputableInPolyTime (fun p : Tables × CNF Nat => p.2.map (shorten p.1)) encStored encCNF :=
    mapWithInput (f := fun (p : Tables × CNF Nat) r => shorten p.1 r) (snd encTables encCNF)
      (shorten_poly.comp ((fst encStored encRow).fst'.prod (snd encStored encRow)))
  have rewritten := (AutarkyProfile.dedup_poly encRow).comp (mapped.comp (signatures_poly.prod g))
  exact ((computableInPolyTime_all_length_le 3).comp g).ite g rewritten

theorem candidate_poly : ComputableInPolyTime candidate encInput encCNF :=
  ((computableInPolyTime_all_length_le 3).comp (fst encCNF encNat)).ite
    (patch_poly.comp (id'.prod WidthThreeProjection.candidate_poly)) WidthThreeProjection.candidate_poly

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  findWithInput (test := fun f v => accepts (f,v)) (CNF.computableInPolyTime_distinctVars encNat)
    ((computableInPolyTime_all_length_le 3).comp candidate_poly)

theorem step_poly : ComputableInPolyTime step encCNF encCNF :=
  optionElimWithInput (body := fun f v => candidate (f,v)) pick_poly id' candidate_poly

private def storageLimit (n : Nat) : Nat := n + (n + inventory n) * (12*n+7)

private theorem inventory_monotone {m n : Nat} (h : m ≤ n) : inventory m ≤ inventory n :=
  Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_left h 1)) 1)) 1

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

def attempt (f : CNF Nat) : Option Bool :=
  if f.all short then WidthThreeProjection.finish (close (UniformAutarky.step f false)) else some false

theorem attempt_exact {f : CNF Nat} {b : Bool} (found : attempt f = some b) : b = true ↔ f ∈ ThreeSAT := by
  have check : f.all short = true ↔ ∀ r ∈ f, r.length ≤ 3 := by simp [List.all_eq_true,short]
  by_cases h : f.all short = true
  · rw [attempt,ite_eq_left h] at found
    change b = true ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
    exact ((WidthThreeProjection.finish_exact found).trans ((close_sat _).trans
      (UniformAutarky.step_sat f false))).trans (and_iff_right (check.mp h)).symm
  · rw [attempt,ite_eq_right h] at found
    cases Option.some.inj found
    simp only [Bool.false_eq_true,false_iff]
    exact fun yes => h (check.mpr yes.1)

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  (computableInPolyTime_all_length_le 3).ite
    (WidthThreeProjection.finish_poly.comp (close_poly.comp (UniformAutarky.step_poly false))) (const (some false))

def probeThree (f : CNF Nat) : Option Bool := (WidthThreeProjection.probeThree f).elim (attempt f) some

theorem probeThree_exact {f : CNF Nat} {b : Bool} (found : probeThree f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : WidthThreeProjection.probeThree f with
  | none => exact attempt_exact (by simpa [probeThree,old] using found)
  | some c =>
    have equal : c = b := by simpa [probeThree,old] using found
    subst c
    exact WidthThreeProjection.probeThree_exact old

theorem probeThree_poly : ComputableInPolyTime probeThree encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) WidthThreeProjection.probeThree_poly
    attempt_poly ((optionSome encBool).comp (snd encCNF encBool))

end CanonicalResidual.PhaseSubclause

#print axioms CanonicalResidual.PhaseSubclause.signatures_poly
#print axioms CanonicalResidual.PhaseSubclause.probeThree_poly
