import ResidualColourPortPhaseForceFactorization
import ResidualColourEdgeCutFactorControls

namespace CanonicalResidual.ColourApexFold.PortPhaseForce.Controls

open EdgeCutFactor.Controls (discord)
open PairQuotient (candidates addEdge identify normalize)

def ports : Edge := (0,1)

def compatible : Graph :=
  (List.range 7,[(0,3),(0,4),(2,3),(2,4),(3,4),(1,2),(0,5),(5,6),(1,6)])

theorem discord_parts :
    TilePartialScan.parts (TwoPortProjection.Discovery.frame (discord,ports)) =
      [[2,3],[4,5,6]] := by decide +kernel

theorem discord_equal_part : inComponent ((discord,ports),[2,3]) = some false := by decide +kernel

theorem discord_different_part : inComponent ((discord,ports),[4,5,6]) = some true := by decide +kernel

theorem compatible_parts :
    TilePartialScan.parts (TwoPortProjection.Discovery.frame (compatible,ports)) =
      [[2,3,4],[5,6]] := by decide +kernel

theorem compatible_forbids_same : inComponent ((compatible,ports),[2,3,4]) = some true := by decide +kernel

theorem compatible_flexible_path : inComponent ((compatible,ports),[5,6]) = none := by decide +kernel

private theorem first_candidate : candidates discord = ports :: (candidates discord).drop 1 := by decide +kernel

private theorem compatible_first_candidate :
    candidates compatible = ports :: (candidates compatible).drop 1 := by decide +kernel

theorem discord_scan : scan discord = some (ports,false) := by
  unfold scan
  conv_lhs => rw [first_candidate]
  have result : atPair (discord,ports) = some false := by
    simp [atPair,discord_parts,fromParts,discord_equal_part]
  simp [result]

theorem compatible_scan : scan compatible = some (ports,true) := by
  unfold scan
  conv_lhs => rw [compatible_first_candidate]
  have result : atPair (compatible,ports) = some true := by
    simp [atPair,compatible_parts,fromParts,compatible_forbids_same]
  simp [result]

theorem discord_step : step discord = normalize (identify discord ports) := by simp [step,discord_scan,enforce,materialize]

theorem compatible_step : step compatible = normalize (addEdge compatible ports) := by
  simp [step,compatible_scan,enforce,materialize]

theorem discord_single_port_after_learning :
    CutFactor.atPort (step discord) 0 = some (0,[2,3]) := by rw [discord_step]; decide +kernel

theorem compatible_edge_cut_after_learning :
    EdgeCutFactor.atPair (step compatible) ports = some (ports,[2,3,4]) := by rw [compatible_step]; decide +kernel

private theorem proper_from_edges (g : Graph) (paint : Nat → Fin 3)
    (checks : g.2.all (fun e => paint e.1 != paint e.2) = true) : Proper g paint := by
  intro x _ y _ link
  rcases adjacent_iff.mp link with h | h
  · exact bne_iff_ne.mp (List.all_eq_true.mp checks (x,y) h)
  · exact (bne_iff_ne.mp (List.all_eq_true.mp checks (y,x) h)).symm

theorem compatible_colourable : Colourable compatible 3 := by
  let paint (x : Nat) : Fin 3 :=
    if x = 1 ∨ x = 3 ∨ x = 5 then 1 else if x = 4 then 2 else 0
  exact ⟨paint,proper_from_edges _ paint (by decide +kernel)⟩

end CanonicalResidual.ColourApexFold.PortPhaseForce.Controls
