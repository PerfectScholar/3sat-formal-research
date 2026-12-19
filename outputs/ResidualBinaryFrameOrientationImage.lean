import ResidualBinaryFrameSelectorOrientation
import ResidualBinaryFrameOrientationNative
import ResidualDenseLinearPaddingNative

/-! The orientation quotient itself still contains a native NP-complete image. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation.Selector

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseLinearPadding (Fixed encFixed fixedSAT fixed_complete)
open SelectorConflicts (selectorState)
open PhaseJoin.AffinePropagationBarrier (encode_poly sat_iff asCNF)

theorem exactMixed_fixed (s : Fixed) : ExactMixed s.1 := by
  refine ⟨?_,s.2.2.2⟩
  intro r hr
  obtain ⟨width,card⟩ := s.2.1.1 r hr
  refine ⟨width,?_⟩
  change (↑(r.map Prod.fst) : Multiset Nat).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (DistinctSupports.support r).card = (r.map Prod.fst).length
  rw [List.length_map,width,card]

theorem quotient_exact {f : CNF Nat} (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) :
    (ConflictTransversal.Orientation.quotient (selectorGraph f)).Satisfiable ↔ f.Satisfiable :=
  (ConflictTransversal.Orientation.quotient_exact (checked_image f)).trans
    ((graph_exact (ready_image f)).trans
      ((trim_sat (SelectorConflicts.frame_width f)).trans (sat_iff f valid)))

def compressed (s : Fixed) : CNF Nat := ConflictTransversal.Orientation.quotient (selectorGraph s.1)

theorem compressed_poly : ComputableInPolyTime compressed encFixed encCNF := by
  have read : ComputableInPolyTime (fun s : Fixed => s.1) encFixed encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have produce := graph_poly.comp (trim_poly.comp (encode_poly.comp read))
  exact ConflictTransversal.Orientation.quotient_poly.comp produce

theorem compressed_exact (s : Fixed) : (compressed s).Satisfiable ↔ s ∈ fixedSAT :=
  quotient_exact (fun r hr => by have h := (exactMixed_fixed s).1 r hr; omega)

theorem compressed_width (s : Fixed) : ∀ r ∈ compressed s, r.length = 3 :=
  quotient_width (exactMixed_fixed s)

theorem compressed_length (s : Fixed) : (compressed s).length = s.1.length :=
  quotient_length (exactMixed_fixed s)

def InImage (f : CNF Nat) : Prop := ∃ s : Fixed, f = compressed s

abbrev Image := {f : CNF Nat // InImage f}

def encImage : Image ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def imageSAT : Set Image := {f | f.1.Satisfiable}

def toImage (s : Fixed) : Image := ⟨compressed s,⟨s,rfl⟩⟩

theorem toImage_poly : ComputableInPolyTime toImage encFixed encImage :=
  compressed_poly.of_enc_eq (fun _ => rfl)

theorem image_reduction : PolyTimeReducible encFixed encImage fixedSAT imageSAT :=
  ⟨toImage,toImage_poly,fun s => (compressed_exact s).symm⟩

theorem image_complete : NPComplete encImage imageSAT := by
  have read : ComputableInPolyTime (fun f : Image => f.1) encImage encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encImage encCNF imageSAT ThreeSAT := by
    refine ⟨Subtype.val,read,?_⟩
    intro f
    obtain ⟨s,hs⟩ := f.2
    change f.1.Satisfiable ↔ (∀ r ∈ f.1, r.length ≤ 3) ∧ f.1.Satisfiable
    rw [hs]
    exact (and_iff_right (fun r hr => (compressed_width s r hr).le)).symm
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,fixed_complete.2.trans image_reduction⟩

theorem P_eq_NP_of_quotient_solver (ask : Image → Bool) (time : ComputableInPolyTime ask encImage encBool)
    (correct : ∀ f, ask f = true ↔ f.1.Satisfiable) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  image_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,time,fun f => (correct f).symm⟩) enc

namespace Examples

private def coupled : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

private def repeated : CNF Nat := [[(0,true),(0,true),(2,true)],[(0,false),(0,false),(2,false)]]

private def quotientWidths (f : CNF Nat) : List Nat :=
  (ConflictTransversal.Orientation.quotient (selectorGraph f)).map List.length

set_option maxHeartbeats 2600000 in
theorem matched_widths : quotientWidths coupled = [3,3] ∧ quotientWidths repeated = [2,2] ∧
    solve (trim (selectorState coupled)) = none ∧ solve (trim (selectorState repeated)) = some true := by
  decide +kernel

private def rawRepeated : CNF Nat := asCNF (selectorState repeated)

set_option maxHeartbeats 3300000 in
theorem raw_uses_orientation : solveShared (AffineAbsorption.reduce (rawRepeated,[])) = some true ∧
    decideCNF 0 rawRepeated = some true := by
  decide +kernel

end Examples
end CanonicalResidual.BinaryFrameMonomials.SharedProjection.Orientation.Selector
