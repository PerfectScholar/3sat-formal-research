import ResidualAffineDenialOrbitCollectiveCoverSolve
import ResidualAffineDenialOrbitKeyCoverControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn)

set_option maxRecDepth 20500
set_option maxHeartbeats 5300000

def cell (rows : List (List Nat)) (word : Word) : Table :=
  (rows.map fun r => ⟨r,false⟩,[word])

def point : Fiber := (([],[⟨[3],false⟩,⟨[4],false⟩]),[false,false])

def partition (sign : Bool) : List Table :=
  [cell [[0],[3]] [false,false],cell [[0],[1],[3]] [true,false,false],
    cell [[0],[1],[4]] [true,sign,false]]

theorem three_part_control :
    OrderedOverlap.pairCovers (bill (point,partition true)) = false ∧
      certified (point,partition true) = true ∧ certified (point,partition false) = false := by
  decide +kernel

def withNoise : List Table :=
  [cell [[0],[3]] [false,false],cell [[1]] [false],cell [[2]] [false],cell [[0],[4]] [true,false]]

theorem pair_rescue :
    OrderedOverlap.tally (bill (point,withNoise)) = none ∧ certified (point,withNoise) = true := by
  decide +kernel

def triangle (sign : Bool) : List Table :=
  [cell [[0]] [false],cell [[1]] [false],cell [[0,1]] [sign]]

theorem same_moments :
    bill (point,triangle false) = bill (point,triangle true) ∧
      certified (point,triangle false) = false ∧ certified (point,triangle true) = false := by
  decide +kernel

def fills (ts : List Table) : Prop :=
  ∀ a : Assignment, (conditioned point).Holds a → ∃ t ∈ ts,signature t.1 a ∈ t.2

theorem opposite_cover : fills (triangle false) ∧ ¬ fills (triangle true) := by
  constructor
  · intro a _
    cases x : a 0 <;> cases y : a 1 <;>
      simp [triangle,cell,signature,AffineDenialOrbit.reading,x,y,Bool.add_eq_xor,Bool.zero_eq_false]
  · intro fillsSome
    let a : Assignment := fun i => i == 0 || i == 1
    have base : (conditioned point).Holds a := by
      change AffineSystem.Holds ([] ++ TwoKernels.pinned point.1.2 point.2) a
      refine (AffineRelativeBasis.holds_append ..).mpr ⟨by simp [AffineSystem.Holds],?_⟩
      exact (TwoKernels.pinned_exact (key := point.1.2) (w := point.2) rfl a).mpr (by decide +kernel)
    have taken := fillsSome a base
    simp [a,triangle,cell,signature,AffineDenialOrbit.reading,Bool.add_eq_xor,Bool.zero_eq_false] at taken

theorem matrix_insufficient :
    ¬ ∃ decideCover : OrderedOverlap.Matrix → Bool,
      ∀ sign, decideCover (bill (point,triangle sign)) = true ↔ fills (triangle sign) := by
  rintro ⟨decideCover,exactFor⟩
  have reported := (exactFor false).mpr opposite_cover.1
  rw [same_moments.1] at reported
  exact opposite_cover.2 ((exactFor true).mp reported)

theorem three_bank_replay :
    let q := KeyCover.Controls.collective
    (KeyCover.close q).2.length = 3 ∧ (close q).2.length = 2 ∧ run q = some true := by
  decide +kernel

#print axioms three_part_control
#print axioms pair_rescue
#print axioms same_moments
#print axioms opposite_cover
#print axioms matrix_insufficient
#print axioms three_bank_replay
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.CollectiveCover.Controls
