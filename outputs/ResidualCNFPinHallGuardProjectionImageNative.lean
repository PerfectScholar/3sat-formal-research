import ResidualCNFPinHallGuardProjectionDiscover
import ResidualBinaryFrameSelectorHardness

/-! The successful-projection image still receives the full binary-encoded 3-SAT reduction. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_poly legalize_exact legalize_valid)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev A := encPair C Ns

theorem encodeImage_poly : ComputableInPolyTime encodeImage C A := by
  have doubled : ComputableInPolyTime visible N N := binary_mul' (const 2) id'
  let recognized := (map doubled).comp (CNF.computableInPolyTime_distinctVars N)
  exact (((fst C Ns).comp PrivateSplit.encode_poly).prod recognized).of_enc_eq (fun _ => rfl)

def prepareImage (f : CNF Nat) : Problem := encodeImage (legalize f)

theorem prepareImage_poly : ComputableInPolyTime prepareImage C A :=
  encodeImage_poly.comp legalize_poly

theorem prepareImage_exact (f : CNF Nat) : (prepareImage f).1.Satisfiable ↔ f ∈ ThreeSAT :=
  (PrivateSplit.encode_sat (legalize f)).trans (legalize_exact f)

abbrev Image := {p : Problem // ∃ f : CNF Nat, p = prepareImage f}

def imageEncoding : Image ↪ List Bool := (Function.Embedding.subtype _).trans A
def imageSAT : Set Image := {p | p.1.1.Satisfiable}

def toImage (f : CNF Nat) : Image := ⟨prepareImage f,⟨f,rfl⟩⟩

theorem toImage_poly : ComputableInPolyTime toImage C imageEncoding :=
  prepareImage_poly.of_enc_eq (fun _ => rfl)

theorem image_width_three (p : Image) : ∀ r ∈ p.1.1,r.length ≤ 3 := by
  obtain ⟨_,f,rfl⟩ := p
  exact image_width (fun r used => (legalize_valid f r used).2)

theorem image_always_compiles (p : Image) :
    trim p.1 = p.1.1 ∧ ∃ g, GuardFactor.compile (trim p.1,p.1.2) = some g := by
  obtain ⟨_,f,rfl⟩ := p
  exact ⟨trim_image _,compiler_accepts _⟩

theorem image_reduction : PolyTimeReducible C imageEncoding ThreeSAT imageSAT :=
  ⟨toImage,toImage_poly,fun f => (prepareImage_exact f).symm⟩

theorem image_complete : NPComplete imageEncoding imageSAT := by
  have read : ComputableInPolyTime (fun p : Image => p.1) imageEncoding A := by
    obtain ⟨_,_,machine⟩ := (id' (encIn := A)).exists_degree
    exact (machine.restrict _).computableInPolyTime
  have back : PolyTimeReducible imageEncoding C imageSAT ThreeSAT :=
    ⟨fun p => p.1.1,(fst C Ns).comp read,fun p => (and_iff_right (image_width_three p)).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans image_reduction⟩

theorem P_eq_NP_of_image_solver (ask : Image → Bool) (time : ComputableInPolyTime ask imageEncoding encBool)
    (correct : ∀ p, ask p = true ↔ p ∈ imageSAT) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  image_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,time,fun p => (correct p).symm⟩) enc

#print axioms encodeImage_poly
#print axioms prepareImage_exact
#print axioms image_always_compiles
#print axioms image_complete
#print axioms P_eq_NP_of_image_solver

end CanonicalResidual.CNFPinHall.CofactorKeys.GuardProjectionImage
