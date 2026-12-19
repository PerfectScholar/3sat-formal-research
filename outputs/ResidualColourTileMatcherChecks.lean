import ResidualColourTileMatcherNative

namespace CanonicalResidual.ColourApexFold.TileMatcher.Checks

def name (x : Nat) : Nat := 1000 - 17*x

def reversed (hole : Nat) (exteriorEdge : Bool) : TwoPortProjection.Proposal :=
  let base := TileBlueprint.graph hole
  let e : Edge := (name 0,name 22)
  let es := base.2.map fun uv => (name uv.1,name uv.2)
  (((base.1.map name).reverse,if exteriorEdge then e::es else es),
    e,((TileBlueprint.retained hole).map name).reverse)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem full_found : TileMatcher.identify (reversed 0 false) = some 0 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem one_missing_found : TileMatcher.identify (reversed 1 false) = some 1 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem exterior_edge_preserved :
    TileMatcher.identify (reversed 1 true) = some 1 ∧
    adjacent (TileMatcher.simplify (reversed 1 true) 1) (name 0) (name 22) = true := by decide +kernel

theorem only_intact_forces_new_edge :
    adjacent (TileMatcher.simplify (reversed 0 false) 0) (name 0) (name 22) = true ∧
    adjacent (TileMatcher.simplify (reversed 1 false) 1) (name 0) (name 22) = false := by decide +kernel

private def linearTag (hole x : Nat) : TileKeys.Counts :=
  (TileKeys.lookup (TileKeys.zero,0) (TileBlueprint.tags hole) x).1

theorem linear_collision_one : linearTag 1 5 = linearTag 1 12 := by decide +kernel

theorem linear_collision_four : linearTag 4 15 = linearTag 4 21 := by decide +kernel

end CanonicalResidual.ColourApexFold.TileMatcher.Checks
