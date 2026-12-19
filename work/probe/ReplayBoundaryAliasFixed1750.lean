import ModThreeResidueBoundaryAliasFixed

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 11000000
set_option maxRecDepth 24000

def far (i : Nat) : Nat := 2^80+i

def relay : List Cell :=
  [⟨far 0,far 1,far 2,1⟩,⟨far 2,far 0,far 1,2⟩,
    ⟨far 1,far 3,far 4,1⟩,⟨far 2,far 4,far 3,2⟩,
    ⟨far 3,far 5,far 6,1⟩,⟨far 4,far 6,far 5,2⟩]

def relayClash : List Cell := relay ++ [⟨far 0,far 5,far 6,0⟩]

theorem relay_three_strict_rounds :
    budget relay = 7 ∧ budget (normalize relay) = 5 ∧
      budget (normalize (normalize relay)) = 3 ∧
      budget (saturate relay) = 1 := by
  decide +kernel

theorem relay_stops_after_three_changes :
    ((step^[3]) (relay,true)).2 = true ∧
      ((step^[4]) (relay,true)).2 = false ∧ productive (saturate relay) = false := by
  decide +kernel

theorem relay_ends_with_decisions :
    finish relay = some true ∧ finish relayClash = some false := by
  decide +kernel

def oneGate : List Cell := [⟨0,1,2,0⟩]

theorem stable_sat_deferred : productive oneGate = false ∧ finish oneGate = none ∧
    ∃ a : Nat → Bool,Models oneGate a := by
  refine ⟨by decide +kernel,by decide +kernel,fun i => i == 2,?_⟩
  intro c used
  obtain rfl := List.mem_singleton.mp used
  unfold Holds
  decide +kernel

def exactOne (x y z : Nat) : List Cell := [⟨x,y,z,0⟩,⟨x,y,z,2⟩]

def allTriples : List Cell :=
  exactOne 0 1 2 ++ exactOne 0 1 3 ++ exactOne 0 2 3 ++ exactOne 1 2 3

private theorem only_one : ∀ x y z : Bool,
    (Allowed 0 x y z ∧ Allowed 2 x y z) ↔ bit x + bit y + bit z = 1 := by
  decide +kernel

private theorem no_four : ∀ x y z w : Bool,
    ¬ (bit x + bit y + bit z = 1 ∧ bit x + bit y + bit w = 1 ∧
      bit x + bit z + bit w = 1 ∧ bit y + bit z + bit w = 1) := by
  decide +kernel

theorem stable_unsat_deferred : productive allTriples = false ∧ finish allTriples = none ∧
    ¬ ∃ a : Nat → Bool,Models allTriples a := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨a,model⟩
  have read (i j k : Nat) (low : (⟨i,j,k,0⟩ : Cell) ∈ allTriples)
      (high : (⟨i,j,k,2⟩ : Cell) ∈ allTriples) :
      bit (a i) + bit (a j) + bit (a k) = 1 :=
    (only_one (a i) (a j) (a k)).mp ⟨model _ low,model _ high⟩
  exact no_four (a 0) (a 1) (a 2) (a 3) ⟨read 0 1 2 (by simp [allTriples,exactOne]) (by simp [allTriples,exactOne]),
    read 0 1 3 (by simp [allTriples,exactOne]) (by simp [allTriples,exactOne]),
    read 0 2 3 (by simp [allTriples,exactOne]) (by simp [allTriples,exactOne]),
    read 1 2 3 (by simp [allTriples,exactOne]) (by simp [allTriples,exactOne])⟩

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed.Replay
