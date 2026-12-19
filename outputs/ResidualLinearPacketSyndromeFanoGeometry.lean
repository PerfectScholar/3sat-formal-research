import ResidualLinearPacketSyndromeFanoMenus

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 16000000
set_option maxRecDepth 23000

def treeEdges : List Edge :=
  (lines.zipIdx.map fun p => (p.1.1,leaf p.2)) ++ allEdges arms

def chordEdges : List Edge :=
  lines.zipIdx.flatMap fun p =>
    [(p.1.1,p.1.2.1),(leaf p.2,p.1.2.2),(p.1.2.1,p.1.2.2)]

private def onArm (w v : Nat) : Bool :=
  (v == w) || (decide (8 ≤ v ∧ v < 15) &&
    (lines[v-8]?.map (fun r => r.1 == w)).getD false)

def edgePotential (e : Edge) (v : Nat) : Bool :=
  if e.1 = 1 ∧ 16 ≤ e.2 then onArm (e.2-14) v || (v == e.2)
  else if 16 ≤ e.1 then onArm e.2 v else v == e.2

def explicitBoard : PhaseJoin.AffineRows.Equations :=
  chordEdges.map fun e =>
    ⟨Fundamental.key e :: ((treeEdges.filter fun d => edgeBit (edgePotential d) e).map Fundamental.key),false⟩

private theorem forest_eq : greedyTree (allEdges (menus false)) = treeEdges := by
  decide +kernel

private theorem chords_eq : Fundamental.chords (allEdges (menus false)) treeEdges = chordEdges := by
  decide +kernel

private theorem unit_on_tree : ∀ e ∈ treeEdges, Realizes treeEdges (unitLabel e) (edgePotential e) := by
  unfold Realizes
  decide +kernel

private theorem depends_from_labels {ts : List Edge} {e d : Edge} {p : Potential}
    (linked : Linked ts e.1 e.2) (known : Realizes ts (unitLabel d) p) :
    Fundamental.depends ts e d = edgeBit p e := by
  apply Bool.eq_iff_iff.mpr
  rw [Fundamental.depends,XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨q,holds⟩
    obtain ⟨yes,onTree⟩ := (Fundamental.experiment_holds ts e d q).mp holds
    exact (linked_labels_agree (fun z hz => (known z hz).trans (onTree z hz).symm) linked).trans yes
  · intro yes
    exact ⟨p,(Fundamental.experiment_holds ts e d p).mpr ⟨yes,known⟩⟩

theorem explicit_board (flip : Bool) : Batch.fullBoard (menus flip) = explicitBoard := by
  have edges : allEdges (menus flip) = allEdges (menus false) := by cases flip <;> rfl
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (menus_simple false)).2
  have spanning := greedyTree_spans nd
  have joined (e : Edge) (he : e ∈ chordEdges) : Linked treeEdges e.1 e.2 := by
    rw [← chords_eq] at he
    have hh := spanning.path e (List.mem_filter.mp he).1
    rwa [forest_eq] at hh
  unfold Batch.fullBoard Fundamental.build explicitBoard
  simp only [edges,forest_eq,chords_eq]
  apply List.map_congr_left
  intro e he
  have path : Fundamental.path treeEdges e =
      (treeEdges.filter fun d => edgeBit (edgePotential d) e) := by
    unfold Fundamental.path
    apply List.filter_congr
    intro d hd
    exact depends_from_labels (joined e he) (unit_on_tree d hd)
  rw [Fundamental.row,path]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus
