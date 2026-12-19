import ResidualTransversalSeparateRows

namespace CanonicalResidual.ConflictTransversal.ClassRelaxation.SeparateRows

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encIndexed := encPair encRow encUnary

private theorem part_poly (slot : Nat) :
    ComputableInPolyTime (fun r => part r slot) encRow encRow := by
  have skip := listDropWithInput (id' (encIn := encRow)) (const (encOut := encUnary) slot)
  have take := listTakeWithInput skip (const (encOut := encUnary) 1)
  have relabel := (binary_mul' (const 2) (fst encNat encBool)).prod (snd encNat encBool)
  exact (ComputableInPolyTime.map relabel).comp take

private theorem wire_poly (slot : Nat) : ComputableInPolyTime (fun i => wire i slot) encUnary encNat := by
  have scaled := binary_mul' (const (encIn := encUnary) 4) unary_to_binary
  have result := binary_add' scaled (const (2 * slot + 1))
  exact result.of_enc_eq (fun i => congrArg encNat (by unfold wire; omega))

private theorem split_poly : ComputableInPolyTime split encIndexed encCNF := by
  let row := fst encRow encUnary
  let i := snd encRow encUnary
  have source (slot : Nat) := (part_poly slot).comp row
  have link (slot : Nat) (phase : Bool) := ((wire_poly slot).comp i).prod (const (encOut := encBool) phase)
  have finalLink (slot : Nat) := cons' (link slot true) (const (encOut := encRow) [])
  have head := listAppend' (source 0) (finalLink 0)
  have middle := listAppend' (cons' (link 0 false) (const (encOut := encRow) []))
    (listAppend' (source 1) (finalLink 1))
  have last := cons' (link 1 false) (source 2)
  have result := cons' head (cons' middle (cons' last (const (encOut := encCNF) [])))
  refine result.of_enc_eq (fun p => congrArg encCNF ?_)
  simp [split]

theorem spread_poly : ComputableInPolyTime spread encCNF encCNF :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => split p) (zipIdx encRow)
    (split_poly.comp (snd encCNF encIndexed))

private def prepare (f : CNF Nat) : CNF Nat := checkedSource (toThreeSATThree f)

private theorem prepare_width (f : CNF Nat) : ∀ r ∈ prepare f, r.length ≤ 3 :=
  fun r hr => ((checkedSource_limits _).1 r hr).2

def fromThreeSAT (f : CNF Nat) : Input := labeled (spread (prepare f))

theorem fromThreeSAT_poly : ComputableInPolyTime fromThreeSAT encCNF encInput :=
  labeled_poly.comp (spread_poly.comp (checkedSource_poly.comp computableInPolyTime_toThreeSATThree))

theorem fromThreeSAT_shape (f : CNF Nat) : Shape (fromThreeSAT f) ∧ Separated (fromThreeSAT f) :=
  ⟨labeled_shape _ (spread_width _) (spread_occurrences _ (prepare_width f) (checkedSource_limits _).2),
    spread_separated _ (prepare_width f)⟩

theorem fromThreeSAT_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ HasTransversal (fromThreeSAT f).1 := by
  exact (mem_ThreeSATThree_toThreeSATThree_iff f).symm.trans
    ((checkedSource_exact _).trans ((spread_exact _ (prepare_width f)).symm.trans (encode_exact _).symm))

def Decision : Set Input := {q | (Shape q ∧ Separated q) ∧ HasTransversal q.1}

theorem decision_hard : NPHard encInput Decision := by
  apply ThreeSAT_npHard.trans
  refine ⟨fromThreeSAT,fromThreeSAT_poly,fun f => ?_⟩
  exact (fromThreeSAT_exact f).trans ⟨fun h => ⟨fromThreeSAT_shape f,h⟩,And.right⟩

theorem P_eq_NP_of_separated_decider (solve : Input → Bool)
    (poly : ComputableInPolyTime solve encInput encBool)
    (exactOnShape : ∀ q, Shape q ∧ Separated q → (solve q = true ↔ HasTransversal q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ fromThreeSAT,poly.comp fromThreeSAT_poly,fun f => ?_⟩
  exact (fromThreeSAT_exact f).trans (exactOnShape _ (fromThreeSAT_shape f)).symm

end CanonicalResidual.ConflictTransversal.ClassRelaxation.SeparateRows
