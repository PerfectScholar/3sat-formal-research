import ResidualPhaseChoiceHellyProductRawWidth
import ResidualAffineScopedImage
import ResidualPhaseAffineProjectionNative
import ResidualAffineCertificateNative
import ResidualBinaryBankScopedAffineNative

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine
open BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius (Job names rows)
open PhaseJoin
open PhaseJoin.AffineRows (encSystem encNames)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Project supplied auxiliary labels after extracting parity equations. The
binary base is supplied alongside the source and is copied to the affine job. -/
def afterExtract (raw : CNF Nat) (ends : Nat × Nat) (base : CNF Nat) (hidden : List Nat) : Job :=
  (AffineRows.project (exteriorSystem (AffineCertificate.extract raw) ends) hidden,base)

private abbrev C := encCNF
private abbrev Ends := encPair encNat encNat

theorem after_extract_poly : ComputableInPolyTime
    (fun p : (CNF Nat × (Nat × Nat)) × (CNF Nat × List Nat) =>
      afterExtract p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair C Ends) (encPair C encNames)) (encPair encSystem C) := by
  let rawAndEnds := fst (encPair C Ends) (encPair C encNames)
  let baseAndHidden := snd (encPair C Ends) (encPair C encNames)
  have sys := exteriorSystem_poly.comp ((AffineCertificate.extract_poly.comp rawAndEnds.fst').prod rawAndEnds.snd')
  exact (PhaseJoin.AffineRows.project_poly.comp (sys.prod baseAndHidden.snd')).prod baseAndHidden.fst'

theorem after_extract_exact {raw base : CNF Nat} (ends : Nat × Nat) {hidden : List Nat}
    (separate : ∀ v ∈ base.vars, v ∉ hidden) (a : Nat → Bool) :
    (afterExtract raw ends base hidden).1.Holds a ∧ base.eval a = true ↔
      ∃ b, Cofactor.AgreesOutside hidden b a ∧
        (exteriorSystem (AffineCertificate.extract raw) ends).Holds b ∧ base.eval b = true := by
  rw [show (afterExtract raw ends base hidden).1 =
    AffineRows.project (exteriorSystem (AffineCertificate.extract raw) ends) hidden from rfl,AffineRows.project_exact]
  constructor
  · rintro ⟨⟨b,agree,affine⟩,model⟩
    exact ⟨b,agree,affine,(CNF.eval_congr (fun v used => agree v (separate v used))).trans model⟩
  · rintro ⟨b,agree,affine,model⟩
    exact ⟨⟨b,agree,affine⟩,(CNF.eval_congr (fun v used => agree v (separate v used))).symm.trans model⟩

theorem after_extract_reify_exact {gs : List AffineCertificate.Gate} {base : CNF Nat}
    {hidden : List Nat} (ends : Nat × Nat) (thin : ∀ r ∈ base, r.length ≤ 2)
    (separate : ∀ v ∈ base.vars, v ∉ hidden)
    (exterior : ∀ g ∈ gs, touchesEquation ends (AffineCertificate.equation g) = false)
    (a : Nat → Bool) :
    (afterExtract (AffineScopedImage.reify gs base) ends base hidden).1.Holds a ∧ base.eval a = true ↔
      ∃ b, Cofactor.AgreesOutside hidden b a ∧ (AffineScopedImage.reify gs base).eval b = true := by
  have system : exteriorSystem (AffineCertificate.extract (AffineScopedImage.reify gs base)) ends =
      AffineScopedImage.repeated gs := by
    rw [AffineScopedImage.extract_reify gs base thin]
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨g,hg,repeatEq⟩ := List.mem_flatMap.mp he
    rw [(List.mem_replicate.mp repeatEq).2,exterior g hg,Bool.not_false]
  rw [after_extract_exact ends separate, system]
  apply exists_congr
  intro b
  exact and_congr_right fun _ =>
    (and_congr (AffineScopedImage.repeated_holds gs b) Iff.rfl).trans
      (AffineScopedImage.reify_eval gs base b).symm

def sharedGates : List AffineCertificate.Gate := [(0,1,4,false),(4,2,3,true)]

def sharedCNF : CNF Nat := AffineScopedImage.reify sharedGates []

def sharedJob : Job := afterExtract sharedCNF (5,6) [] [4]

def four : AffineEquation Nat := ⟨[0,1,2,3],true⟩

theorem shared_system : sharedJob.1 = [four] := by decide +kernel

theorem shared_exact (a : Nat → Bool) :
    four.Holds a ↔ ∃ b, Cofactor.AgreesOutside [4] b a ∧ sharedCNF.eval b = true := by
  have exactSource := after_extract_reify_exact (gs := sharedGates) (base := []) (hidden := [4])
    (5,6) (by simp) (by simp [CNF.vars]) (by
      intro g hg
      simp only [sharedGates,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl <;> decide) a
  change sharedJob.1.Holds a ∧ CNF.eval a ([] : CNF Nat) = true ↔ _ at exactSource
  simpa only [sharedCNF,shared_system,CNF.eval_nil,and_true,AffineSystem.Holds,List.mem_singleton,forall_eq] using exactSource

private def sharedStart : ChoicePair.State :=
  let compiled := rows sharedJob (BinaryAffine.summary sharedJob.2 (names sharedJob))
  let base := sharedJob.2 ++ BinaryAffine.binaryCore compiled
  ChoicePair.start (BinaryAffine.summary base (names sharedJob)) (ChoicePath.remaining compiled)

theorem shared_start_width : sharedStart.1 = [([(0,true),(1,true),(2,true),(3,true)],0)] := by
  decide +kernel

theorem shared_wider_than_raw :
    ¬ TernaryDomains sharedStart := by
  intro bound
  have r : ([(0,true),(1,true),(2,true),(3,true)],0) ∈ sharedStart.1 := by simp only [shared_start_width,List.mem_singleton]
  have tooSmall := bound _ r
  exact (Nat.not_succ_le_self 3) tooSmall

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.RawWidth

