import ResidualAffineSignalFreeProjection
import ResidualCNFParityEliminationSupportForest

namespace CanonicalResidual.AffineSignalProjection.FreeProjection

open Cslib.Logic.PL
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Edge Linked edgeBit Realizes unitLabel)

set_option maxRecDepth 5800
set_option maxHeartbeats 2800000

private def pair (e : Edge) : Signal := [e.1,e.2]

private theorem pair_inj : Function.Injective pair := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [pair] using h

private theorem pair_value (a : Nat → Bool) (e : Edge) : value a (pair e) = edgeBit a e := by
  change a e.1 + (a e.2 + 0) = (a e.1 ^^ a e.2)
  rw [add_zero,Bool.add_eq_xor]

private theorem edge_label (e d : Edge) : (pair d == pair e) = unitLabel e d := by
  by_cases eq : d = e
  · subst d
    simp [unitLabel]
  have no : (pair d == pair e) = false :=
    Bool.eq_false_iff.mpr (fun h => eq (pair_inj (beq_iff_eq.mp h)))
  simp [no,unitLabel,eq]

theorem free_iff_bridge {edges : List Edge} {e : Edge} (seen : e ∈ edges) :
    free (edges.map pair,pair e) = true ↔ ¬ Linked (edges.filter fun d => d != e) e.1 e.2 := by
  rw [free_exact]
  let keep := edges.filter fun d => d != e
  have reports (a : Nat → Bool) :
      (∀ s ∈ edges.map pair,value a s = (s == pair e)) ↔ Realizes edges (unitLabel e) a := by
    simp only [List.forall_mem_map,pair_value,edge_label,Realizes]
  constructor
  · rintro ⟨a,h⟩ path
    have bits := (reports a).mp h
    have zero : Realizes keep (fun _ => false) a := by
      intro d hd
      obtain ⟨used,ne⟩ := List.mem_filter.mp hd
      have apart : d ≠ e := fun eq => by subst d; simp at ne
      simpa [unitLabel,apart] using bits d used
    have same := CanonicalResidual.ParityElimination.WidthTwo.SupportForest.linked_zero zero path
    have one := bits e seen
    simp [edgeBit,unitLabel,same] at one
  · intro bridge
    have zero : Realizes keep (unitLabel e) (fun _ => false) := by
      intro d hd
      have apart : d ≠ e := fun eq => by
        subst d
        have rejects := (List.mem_filter.mp hd).2
        simp at rejects
      simp [edgeBit,unitLabel,apart]
    obtain ⟨a,realized⟩ :=
      CanonicalResidual.ParityElimination.WidthTwo.SupportForest.add_free_edge bridge zero
    apply Exists.intro a
    apply (reports a).mpr
    intro d hd
    apply realized d
    by_cases eq : d = e
    · simp [eq]
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd,by simpa using eq⟩)

private def first : Signal := [0,1]
private def second : Signal := [3,4]
private def centre : Signal := [6,7]
private def duplicate : Signal := [7,6,8,8]

private def fixture (sign : Bool) : Formula :=
  [[(first,true),(centre,true)],[(second,true),(duplicate,sign)],
   [([1,2],true),([1,2],false)],[([0,2],true),([0,2],false)],
   [([4,5],true),([4,5],false)],[([3,5],true),([3,5],false)]]

theorem matched_counts (sign : Bool) :
    (supports (fixture sign)).length = 8 ∧
    (supports (normalize (fixture sign))).length = 7 ∧
    (residue (supports (normalize (fixture sign)))).length = 6 := by
  cases sign <;> decide +kernel

theorem same_sign_disappears : strip (fixture true) = some [] := by decide +kernel

def transmitted : Formula :=
  [[([1,0],true),([4,3],true)],[([4,3],true),([1,0],true)]]

theorem opposite_output : strip (fixture false) = some transmitted := by decide +kernel

theorem opposite_sign_transmits (a : Nat → Bool) :
    transmitted.eval (value a) = (value a first || value a second) := by
  have first_rev : value a [1,0] = value a first := by simp [first,value,add_comm]
  have second_rev : value a [4,3] = value a second := by simp [second,value,add_comm]
  simp only [transmitted,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval_mk,Bool.or_false,Bool.and_true,first_rev,second_rev]
  generalize value a first = x
  generalize value a second = y
  cases x <;> cases y <;> rfl

end CanonicalResidual.AffineSignalProjection.FreeProjection
