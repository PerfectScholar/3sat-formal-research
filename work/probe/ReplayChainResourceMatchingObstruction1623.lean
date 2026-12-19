import ResidualChainResourceMatchingObstruction
import ReplayAffineEmptyThreeOuterProjection1620

namespace CanonicalResidual.ChainMatching.Resources.ObstructionTests

open Cslib.Logic.PL ProjectionWidth
open SemanticSupport.ChoiceMatching.Relations (Obstruction)
open AffineEmptyThreeEncoding.OuterProjection.Tests (shuffled)

set_option maxHeartbeats 1000000

def menus : Demands := [[1,3],[2,4]]

private def pair (x y : Nat) : Clause Nat := [(x,false),(y,false)]

def onlyEnds : CNF Nat := [pair 1 2,pair 3 4]
def path : CNF Nat := onlyEnds ++ [pair 3 2]

private def a : ChoicePair.Choice := (0,1,true)
private def b : ChoicePair.Choice := (1,2,true)
private def c : ChoicePair.Choice := (0,3,true)
private def d : ChoicePair.Choice := (1,4,true)
private abbrev OfferEdge := SemanticSupport.ChoiceMatching.Relations.Edge

theorem alternating_path_certificate : Obstruction (collisionCompatibility path) (offerPool menus) :=
  .alternating (a := a) (b := b) (c := c) (d := d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel)

private theorem menu_rows {x : ChoicePair.Choice} (used : x ∈ offerPool menus) :
    x.1 = 0 ∨ x.1 = 1 := by
  obtain ⟨valid,_⟩ := option_index.mp used
  change x.1 < 2 at valid
  omega

private theorem edge_row_neq {x y : ChoicePair.Choice}
    (edge : OfferEdge (collisionCompatibility path) x y) : x.1 ≠ y.1 :=
  bne_iff_ne.mp (Bool.and_eq_true_iff.mp edge).1

theorem triple_test_alone_passes :
    ∀ a ∈ offerPool menus, ∀ b ∈ offerPool menus, ∀ c ∈ offerPool menus,
      OfferEdge (collisionCompatibility path) a b → OfferEdge (collisionCompatibility path) b c →
      a.1 ≠ c.1 → OfferEdge (collisionCompatibility path) a c := by
  intro x hx y hy z hz xy yz apart
  have ha := menu_rows hx
  have hb := menu_rows hy
  have hc := menu_rows hz
  have na := edge_row_neq xy
  have nb := edge_row_neq yz
  exact (by omega : False).elim

theorem removing_middle_conflict_restores_matching :
    attempt path menus = none ∧ attempt onlyEnds menus = some true := by
  exact ⟨(attempt_none_iff_obstruction _ _).mpr alternating_path_certificate,by decide +kernel⟩

def native (pairs : CNF Nat) : CNF Nat :=
  [[(10,true)],[(12,false)],[(20,true)],[(22,false)],
   sourceClause (10,3,11),sourceClause (11,1,12),
   sourceClause (20,4,21),sourceClause (21,2,22)] ++ pairs

def recovered (pairs : CNF Nat) : CNF Nat :=
  CompanionSquare.collapseForMatching (shuffled (AffineEmptyThreeEncoding.Padding.build (native pairs)))

#eval do
  let before := recovered path
  let after := recovered onlyEnds
  let menusBefore := demands before
  let menusAfter := demands after
  let result := (Lifting.inspect before,Lifting.inspect after)
  IO.println s!"recovered clauses before and after deleting the middle conflict: {repr (before.length,after.length)}"
  IO.println s!"recovered menu lengths and resource results: {repr
    (menusBefore.map List.length,menusAfter.map List.length,result)}"
  if before.length != 11 || after.length != 10 || menusBefore.map List.length != [2,2] ||
      menusAfter.map List.length != [2,2] || result != (none,some true) then
    throw (IO.userError "The prepared formulas did not produce the expected resource-class outcomes.")

end CanonicalResidual.ChainMatching.Resources.ObstructionTests
