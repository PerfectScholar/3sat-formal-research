import ResidualBorrowedCoverRekeyedComponentsSolver
import ResidualBorrowedCoverPaletteWidthNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19500
set_option maxHeartbeats 0

def duplicatedMenus : Rows :=
  [[(1,true),(2,true),(3,true)],[(4,true),(5,true),(6,true)],[(7,true),(8,true),(9,true)],
    [(1,false),(4,false)],[(1,false),(5,false)],[(2,false),(4,false)],[(2,false),(5,false)],
    [(3,false),(7,false)],[(3,false),(8,false)],[(6,false),(9,false)]]

private theorem menus_fixed :
    cut (collisions duplicatedMenus) (domains duplicatedMenus).length (catalogue duplicatedMenus) =
      catalogue duplicatedMenus :=
  beq_iff_eq.mp (by decide +kernel)

private theorem menus_normalized : NeighborhoodCut.normalized duplicatedMenus = catalogue duplicatedMenus := by
  unfold NeighborhoodCut.normalized close
  rw [Function.iterate_fixed menus_fixed]

theorem duplicated_menus_need_rekey :
    NeighborhoodCut.solveCut duplicatedMenus = none ∧
      ((solveRekey duplicatedMenus).getD none).isSome = true := by
  constructor
  · unfold NeighborhoodCut.solveCut
    rw [menus_normalized]
    decide +kernel
  · unfold solveRekey
    rw [menus_normalized]
    decide +kernel

private def single (v row : Nat) : Job := (v,rowKey row,rowKey v)

def pathOptions : List Job :=
  [single 1 0,single 4 0,single 2 1,single 5 1,single 3 2,single 6 2]

def pathDenials : Rows := [[(1,false),(2,false)],[(2,false),(3,false)]]

theorem compatible_path_endpoints_stay_open :
    runBoard pathDenials 3 pathOptions = none ∧
      (pathDenials.eval (fun v => [4,5,6].contains v)) = true := by decide +kernel

private def decodeColor (live : List Job) (i : Nat) : Nat :=
  (live[i]?.map fun j => (Nat.unpair j.1).2).getD 0

private theorem palette_color_of_entry {m n : Nat} {a : Indexed}
    (ha : a ∈ (PaletteWidth.privateBoard m n).zipIdx) :
    ∃ p : PaletteWidth.Cell m n, PaletteWidth.privateJob p = a.1 ∧
      decodeColor (PaletteWidth.privateBoard m n) a.2 = p.2.val := by
  have fromBoard : a.1 ∈ PaletteWidth.privateBoard m n := by
    rw [← List.zipIdx_map_fst 0 (PaletteWidth.privateBoard m n)]
    exact List.mem_map_of_mem ha
  obtain ⟨p,_,same⟩ := List.mem_map.mp fromBoard
  refine ⟨p,same,?_⟩
  unfold decodeColor
  rw [List.mem_zipIdx_iff_getElem?.mp ha,← same]
  simp [PaletteWidth.privateJob,PaletteWidth.tag,Nat.unpair_pair]

theorem palette_representation (m n : Nat) :
    Represents (PaletteWidth.table m n) (PaletteWidth.privateBoard m n).zipIdx
      (decodeColor (PaletteWidth.privateBoard m n)) := by
  intro a ha b hb apart
  obtain ⟨p,oldA,colA⟩ := palette_color_of_entry ha
  obtain ⟨q,oldB,colB⟩ := palette_color_of_entry hb
  have rows : p.1 ≠ q.1 := by
    intro eq
    apply apart
    rw [← oldA,← oldB]
    exact congrArg (fun r : Fin m => rowKey r.val) eq
  rw [colA,colB]
  constructor
  · intro color
    refine blocked_iff.mpr ⟨apart,Or.inr ?_⟩
    rw [← oldA,← oldB]
    exact (PaletteWidth.palette_clash (a := p) (b := q)).mpr ⟨rows,Fin.ext color⟩
  · intro denied
    rcases (blocked_iff.mp denied).2 with shared | taboo
    · rw [← oldA,← oldB] at shared
      have tagEq : PaletteWidth.tag p = PaletteWidth.tag q := by
        simpa [rightKey,PaletteWidth.privateJob,rowKey] using shared
      exact (rows (congrArg Prod.fst (PaletteWidth.tag_inj m n tagEq))).elim
    · rw [← oldA,← oldB] at taboo
      exact congrArg (fun c : Fin n => c.val) ((PaletteWidth.palette_clash (a := p) (b := q)).mp taboo).2

theorem palette_rejected {m n : Nat} (crowded : n < m) :
    runBoard (PaletteWidth.table m n) m (PaletteWidth.privateBoard m n) = some none := by
  have detected := (run_recognition (count := m)).mpr ⟨_,palette_representation m n⟩
  cases result : runBoard (PaletteWidth.table m n) m (PaletteWidth.privateBoard m n) with
  | none => simp [result] at detected
  | some v =>
    cases v with
    | none => rfl
    | some values =>
      have hit : runBoard (PaletteWidth.table m n) (PaletteWidth.left m).length
          (PaletteWidth.privateBoard m n) = some (some values) := by
        simpa only [PaletteWidth.left_length] using result
      obtain ⟨xs,full,safe,_⟩ := run_sat hit
      exact (Nat.not_le_of_lt crowded ((PaletteWidth.safe_matching_iff ..).mp ⟨xs,full,safe⟩)).elim

theorem palette_small_replay :
    runBoard (PaletteWidth.table 3 2) 3 (PaletteWidth.privateBoard 3 2) = some none :=
  by decide +kernel

#print axioms duplicated_menus_need_rekey
#print axioms compatible_path_endpoints_stay_open
#print axioms palette_representation
#print axioms palette_rejected
#print axioms palette_small_replay

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey
