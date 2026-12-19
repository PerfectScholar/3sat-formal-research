import ResidualFanoRectangleBinaryWiringNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.Controls

open Cslib.Logic.PL Cslib.Complexity
open Projection (packet)

set_option maxHeartbeats 1950000

def signedPair : CNF Nat :=
  [[(0,true),(1,false),(2,true)],[(0,false),(1,true),(2,false)]]

private theorem signedPair_NAE : signedPair ∈ NAEEUThreeSAT := by
  refine ⟨(EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel),?_⟩
  exact ⟨fun _ => false,by decide +kernel⟩

theorem opposite_wired_images :
    (image signedPair).Satisfiable ∧ ¬ (encode rejectionSource).Satisfiable ∧
      (exterior rejectionSource).Satisfiable ∧ (Overlap.packetBank (packets rejectionSource)).Satisfiable := by
  obtain ⟨x,_,body⟩ := exterior_extends rejectionSource (fun _ => false)
  exact ⟨(image_exact _).mpr signedPair_NAE,rejection_encoded_false,
    ⟨x,body⟩,packet_bank_satisfiable _⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.Controls
