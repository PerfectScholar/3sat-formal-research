import ResidualAffineSignalExteriorMixed
import ResidualAffineSignalExteriorRelativeControls

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.Controls

open Cslib Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases accepts hull hull_implies)

set_option maxRecDepth 11500
set_option maxHeartbeats 4800000

private def stalled : State := Relative.Controls.withFrame false Relative.Controls.atMostOne

theorem recovers_previous_fixed_point :
    Relative.solve 1 stalled = none ∧
      (advance 1 stalled).map (fun q => q.1.length) = some 1 ∧
      solve 1 1 stalled = some true := by decide +kernel

private def names : List Nat := [10,11,12]
private def point (a b c : Bool) : Pins := [(10,a),(11,b),(12,c)]
private def singles : Phases := [point true false false,point false true false,point false false true]

private def cube : Phases :=
  [point false false false,point false false true,point false true false,point false true true,
   point true false false,point true false true,point true true false,point true true true]

theorem full_cube_uses_both :
    (summarize (names,cube,singles)).map (fun q => (q.1.length,q.2.length)) = some (1,4) := by
  decide +kernel

theorem affine_alone_admits_all_true {g : Equations}
    (scope : ∀ e ∈ g,e.vars ⊆ names)
    (valid : ∀ p ∈ singles,g.Holds (AffineHull.bit p)) :
    g.Holds (AffineHull.bit (point true true true)) := by
  have test : (AffineHull.equations (names,singles)).all
      (fun e => affineTest (point true true true,e)) = true := by decide +kernel
  have inHull : (AffineHull.equations (names,singles)).Holds (AffineHull.bit (point true true true)) :=
    fun e used => (affineTest_exact _ _).mp (List.all_eq_true.mp test e used)
  exact fun e used => AffineHull.respects_each_affine inHull (scope e used) (fun p hp => valid p hp e used)

theorem binary_alone_admits_all_false {g : CNF Nat}
    (scope : ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ names)
    (valid : ∀ p ∈ singles,accepts g p = true) :
    accepts g (point false false false) = true :=
  hull_implies scope valid (by decide +kernel)

private def extra : Phases := point true true false :: singles

theorem adding_one_profile_can_block_mixed_summary :
    ¬ ∃ g : State,Scoped g names ∧ ∀ p ∈ cube,Admits g p ↔ p ∈ extra := by
  have subset : extra ⊆ cube := by
    intro p used
    simp only [extra,singles,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> decide
  have failure : summarize (names,cube,extra) = none := by decide +kernel
  intro candidate
  have found := (summarize_iff subset).mpr candidate
  simp [failure] at found

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.Controls
