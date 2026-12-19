import ModThreeResidueProductBoardNative
import ModThreeResidueLocalShare

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Replay

open Cslib.Logic.PL
open Glue (Cell accepts)

set_option maxHeartbeats 7900000
set_option maxRecDepth 21000

def touching : List Cell := [⟨7,2,18,2⟩,⟨2,7,33,1⟩]
def apart : List Cell := [⟨7,2,18,2⟩,⟨4,9,33,1⟩]

theorem different_pair_counts :
    (compile touching).1.length = 5 ∧ (compile apart).1.length = 6 ∧
      (compile touching).2.length = 2 ∧ (compile apart).2.length = 2 := by
  decide +kernel

def single : List Cell := [⟨0,1,2,2⟩]
def forbidden (i : Nat) : Bool := i == 0 || i == 1

theorem product_consistency_is_necessary :
    Holds (compile single) forbidden (fun _ => false) ∧
      ¬(∃ p : Key → Bool,Consistent (compile single) forbidden p ∧ Holds (compile single) forbidden p) := by
  constructor
  · unfold Holds
    decide +kernel
  · intro models
    have boundary := (compile_exact single forbidden).mp models
    exact (by decide +kernel : ¬Allowed 2 true true false) (boundary 0 (by decide))

private theorem nae_witness_only_xy :
    ∀ i : Fin 128,(chart 0 (fun b => packetWitness 0 b i)).xz = 0 := by
  decide +kernel

theorem installed_witness_one_product (pole : F) {i : Nat} (used : i ∈ (positivePacket pole).vars)
    {b : Boundary} (allowed : Allowed pole b.1 b.2.1 b.2.2) :
    let f := chart pole (fun v => packetWitness pole v i)
    f.xz = 0 ∧ f.read b = bit (packetWitness pole b i) := by
  refine ⟨?_,chart_exact pole _ b allowed⟩
  by_cases h : pole = 0
  · subst pole
    have fit : i < 128 := of_decide_eq_true (List.all_eq_true.mp (Glue.live_bound 0) i used)
    exact nae_witness_only_xy ⟨i,fit⟩
  · exact chart_one_product h _

theorem reconstructed_packet_reads {n k : Nat} {c : Cell} {a : Nat → Bool}
    (model : (Glue.packet n k c).evalOne a = true) {i : Nat}
    (used : i ∈ (positivePacket c.pole).vars) :
    let f := chart c.pole (fun v => packetWitness c.pole v i)
    f.xz = 0 ∧ f.read (a c.x,a c.y,a c.z) = bit (a (Glue.rename n k c i)) := by
  have value := installed_witness_one_product c.pole used (b := (a c.x,a c.y,a c.z))
    (Glue.packet_restrict model)
  refine ⟨value.1,value.2.trans ?_⟩
  exact congrArg bit (Glue.Share.packet_observed model used).symm

#eval [(compile touching).1,(compile apart).1]

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Replay
