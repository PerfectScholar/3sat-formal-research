import ResidualBinaryTorsoTwoCutEarly
import ResidualBinaryTorsoTwoCutCoverage

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Early

open Cslib.Logic.PL

private def critical : Bits := (true,false)
private def closed (_ : Bits) : Bool := false
private def openAt (b : Bits) : Bool := b == critical

private def singleUnknown (reply : Option Bool) (arm : Nat) (b : Bits) : Option Bool :=
  if arm == 1 && b == critical then reply else some true

theorem closed_unknown (reply : Option Bool) :
    count closed (singleUnknown reply) [0,1,2] =
      (((some false,some false),(some false,some false)),0) := by
  rcases reply with _ | (_ | _) <;> rfl

theorem open_unknown : count openAt (singleUnknown none) [0,1,2] =
    (((some false,some false),(none,some false)),3) := rfl

theorem open_distinguishes :
    (count openAt (singleUnknown (some true)) [0,1,2]).1 =
      ((some false,some false),(some true,some false)) ∧
    (count openAt (singleUnknown (some false)) [0,1,2]).1 =
      ((some false,some false),(some false,some false)) := ⟨rfl,rfl⟩

set_option maxHeartbeats 5000000 in
theorem signed_counts :
    (arms (signedTheta false,(0,1))).length = 3 ∧
    (arms (signedTheta true,(0,1))).length = 3 ∧
    inspectCount (signedTheta false,(0,1)) =
      (((some true,some false),(some false,some true)),10) ∧
    inspectCount (signedTheta true,(0,1)) =
      (((some false,some false),(some false,some false)),10) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def guardedTheta : CNF Nat := [[(0,true)],[(0,false)]] ++ signedTheta false

set_option maxHeartbeats 3500000 in
theorem guarded_counts : (arms (guardedTheta,(0,1))).length = 3 ∧
    inspectCount (guardedTheta,(0,1)) = (((some false,some false),(some false,some false)),0) := by
  exact ⟨rfl,rfl⟩

end CanonicalResidual.BinaryTorsoPath.TwoCut.Early
