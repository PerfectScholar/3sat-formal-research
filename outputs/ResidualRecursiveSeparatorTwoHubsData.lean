import ResidualRecursiveSeparatorConnected
import ResidualSeparatorJoinedBackground

namespace CanonicalResidual.FourCube.RecursiveSeparator.Examples

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)

def base : Query := ComponentFrames.Examples.family 12 true

def inner : Query := Separator.Examples.joined base 6

def doubleJoined : Query := Separator.Examples.joined inner 7

def outer (b : Bool) : Query := Separator.restricted (ComponentFrames.frame doubleJoined) 7 b

def both (b c : Bool) : Query := Separator.restricted (ComponentFrames.frame (outer b)) 6 c

def links1 := Separator.Examples.linksTo 6 (bg base).distinctVars
def links2 := Separator.Examples.linksTo 7 (bg inner).distinctVars

def unary (b c : Bool) : CNF Nat :=
  (links1.restrict 6 c) ++ ((links2.restrict 7 b).restrict 6 c)

theorem small (b c : Bool) : ∀ r ∈ unary b c,r.length ≤ 1 := by
  cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1600000 in
theorem same_after_two (b c : Bool) :
    (both b c).1 = (addRows base (unary b c)).1 ∧ (both b c).2.1 = base.2.1 := by
  cases b <;> cases c <;> constructor <;> decide +kernel

theorem outer_flags (b : Bool) :
    connectedBy (ComponentFrames.frame (outer b)) 6 = true ∧
      ComponentFrames.noEmpty (ComponentFrames.frame (outer b)) = true := by
  cases b <;> decide +kernel

theorem root_flags :
    connectedBy (ComponentFrames.frame doubleJoined) 7 = true ∧
      ComponentFrames.noEmpty (ComponentFrames.frame doubleJoined) = true := by decide +kernel

def cutTrue (v : Nat) : Query := Separator.restricted (ComponentFrames.frame doubleJoined) v true
def witnessHub (v : Nat) := if v = 7 then 6 else 7

set_option maxRecDepth 28000 in
set_option maxHeartbeats 10000000 in
theorem every_single_cut_over_budget : ∀ v ∈ (bg doubleJoined).distinctVars,
    connectedBy (ComponentFrames.frame (cutTrue v)) (witnessHub v) = true ∧
    ComponentFrames.noEmpty (ComponentFrames.frame (cutTrue v)) = true ∧
    PackedCover.room (ComponentFrames.localInput (ComponentFrames.frame (cutTrue v))) = false := by
  decide +kernel

end CanonicalResidual.FourCube.RecursiveSeparator.Examples
