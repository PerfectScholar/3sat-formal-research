import ResidualPairEntailmentShape

namespace CanonicalResidual.PairEntailment

open Cslib.Logic.PL

private def unsatSource : CNF Nat :=
  CNF.relabel Fin.val (DistinctSupportPins.excluded :: DistinctSupportPins.pins)

private def satSource : CNF Nat :=
  CNF.relabel Fin.val ([((3 : Fin 8),false),(4,true),(5,true)] :: DistinctSupportPins.pins)

private def sample (v : Nat) : Bool := v == 6
private def noImage := image 8 unsatSource
private def yesImage := image 8 satSource

private def pairOnly (f : CNF Nat) : List TernaryPairEvidence.Witness :=
  (TernaryPairEvidence.witnesses f).filter fun w => w.1.1 == 0 && w.1.2.1 == 1

#guard (noImage.length,yesImage.length) == (71,71)
#guard SupportBlindReduction.nativeShapeCheck noImage && SupportBlindReduction.nativeShapeCheck yesImage
#guard pairOnly noImage == (List.range 8).map (fun i => ((0,1,false),tailName i))
#guard pairOnly noImage == pairOnly yesImage
#guard noImage.eval (lift unsatSource sample false false false)
#guard noImage.eval (lift unsatSource sample true true false)
#guard yesImage.eval (lift satSource sample false true true)
#guard yesImage.eval (lift satSource sample true false true)
#guard (List.range 8).all (fun i => !(lift satSource sample false true true (tailName i)))

example : Entails noImage := by
  have shape : DistinctSupports.DistinctThree unsatSource :=
    (SupportBlindReduction.nativeShapeCheck_iff unsatSource).mp (by decide)
  apply (entails_iff 8 unsatSource (fun r hr => (shape.1 r hr).1)).mpr
  rintro ⟨a,model⟩
  apply DistinctSupportPins.contradictory_extension
  exact ⟨a ∘ Fin.val,by simpa [unsatSource,CNF.eval_relabel] using model⟩

end CanonicalResidual.PairEntailment
