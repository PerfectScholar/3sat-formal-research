import ResidualColourTilePartialBlueprint
import ResidualColourTileMatcher

namespace CanonicalResidual.ColourApexFold.TilePartialBlueprint

open AnchoredRefinement (separates)

def cutCheck (p : Edge) : Bool := separates (badges p)

set_option maxHeartbeats 12000000
set_option maxRecDepth 40000

private theorem first1 : (cutsFor 1).all cutCheck = true := by decide +kernel
private theorem first2 : (cutsFor 2).all cutCheck = true := by decide +kernel
private theorem first3 : (cutsFor 3).all cutCheck = true := by decide +kernel
private theorem first4 : (cutsFor 4).all cutCheck = true := by decide +kernel
private theorem first5 : (cutsFor 5).all cutCheck = true := by decide +kernel
private theorem first6 : (cutsFor 6).all cutCheck = true := by decide +kernel
private theorem first7 : (cutsFor 7).all cutCheck = true := by decide +kernel
private theorem first8 : (cutsFor 8).all cutCheck = true := by decide +kernel
private theorem first9 : (cutsFor 9).all cutCheck = true := by decide +kernel
private theorem first10 : (cutsFor 10).all cutCheck = true := by decide +kernel
private theorem first11 : (cutsFor 11).all cutCheck = true := by decide +kernel
private theorem first12 : (cutsFor 12).all cutCheck = true := by decide +kernel
private theorem first13 : (cutsFor 13).all cutCheck = true := by decide +kernel
private theorem first14 : (cutsFor 14).all cutCheck = true := by decide +kernel
private theorem first15 : (cutsFor 15).all cutCheck = true := by decide +kernel
private theorem first16 : (cutsFor 16).all cutCheck = true := by decide +kernel
private theorem first17 : (cutsFor 17).all cutCheck = true := by decide +kernel
private theorem first18 : (cutsFor 18).all cutCheck = true := by decide +kernel
private theorem first19 : (cutsFor 19).all cutCheck = true := by decide +kernel
private theorem first20 : (cutsFor 20).all cutCheck = true := by decide +kernel

theorem all_cuts_separate : doubleCuts.all cutCheck = true := by
  apply List.all_eq_true.mpr
  intro p used
  obtain ⟨a,inside,found⟩ := List.mem_flatMap.mp used
  have checked : (cutsFor a).all cutCheck = true := by
    obtain ⟨positive,bounded⟩ := mem_privateNames.mp inside
    interval_cases a
    · exact first1
    · exact first2
    · exact first3
    · exact first4
    · exact first5
    · exact first6
    · exact first7
    · exact first8
    · exact first9
    · exact first10
    · exact first11
    · exact first12
    · exact first13
    · exact first14
    · exact first15
    · exact first16
    · exact first17
    · exact first18
    · exact first19
    · exact first20
    · decide +kernel
  exact List.all_eq_true.mp checked p found

theorem cut_separates {p : Edge} (permitted : p ∈ doubleCuts) :
    separates (badges p) = true := List.all_eq_true.mp all_cuts_separate p permitted

theorem old_keys_collide :
    TileKeys.lookup (TileKeys.zero,0) (TileKeys.keys (double (1,10)) (0,22)) 15 =
      TileKeys.lookup (TileKeys.zero,0) (TileKeys.keys (double (1,10)) (0,22)) 20 := by
  decide +kernel

private def symmetricHoles : List Nat := [1,4,18,20]
private def symmetricGraph : Graph := graph symmetricHoles

private def symmetry : List Edge :=
  [(0,0),(22,22),(2,14),(14,2),(3,5),(5,3),(6,12),(12,6),(7,8),(8,7),
    (10,16),(16,10),(11,19),(19,11),(15,21),(21,15),(9,9),(13,13),(17,17)]

theorem actual_symmetry :
    TileKeys.Renames symmetricGraph symmetricGraph (TileMatcher.decode symmetry) ∧
      TileMatcher.decode symmetry 0 = 0 ∧ TileMatcher.decode symmetry 22 = 22 :=
  TileMatcher.verify_sound (p := (0,22)) (m := symmetry)
    (graph_nodup symmetricHoles) (graph_nodup symmetricHoles) (by decide +kernel)

theorem four_hole_symmetry (rounds : Nat) :
    TileKeys.lookup 0 (AnchoredRefinement.refine symmetricGraph (0,22) rounds) 2 =
      TileKeys.lookup 0 (AnchoredRefinement.refine symmetricGraph (0,22) rounds) 14 :=
  AnchoredRefinement.automorphic_tie actual_symmetry.1 (first symmetricHoles) (last symmetricHoles)
    actual_symmetry.2.1 actual_symmetry.2.2 rounds (by decide +kernel)

end CanonicalResidual.ColourApexFold.TilePartialBlueprint
