import ResidualColourTileBlueprint

namespace CanonicalResidual.ColourApexFold.TileBlueprint

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 40000 in
theorem catalogue_separates : holes.all uniqueTags = true := by decide +kernel

end CanonicalResidual.ColourApexFold.TileBlueprint
