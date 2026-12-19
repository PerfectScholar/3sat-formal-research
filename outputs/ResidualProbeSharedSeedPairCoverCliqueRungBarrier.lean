import ResidualProbeSharedSeedPairCoverCliqueRungRecognize
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderObstruction

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs

open CoverEliminate (edgeTable vertexTable tableOf)
open CoverEliminate.Scope (erase)
open CoverEliminate.Order.Blocks (Together Schedules)

theorem check_self {rs : Edges} (simple : (labels rs).Nodup) : check (graph rs) rs = true := by
  have allPresent : (graph rs).all (edgeIn (graph rs)) = true := by
    apply List.all_eq_true.mpr
    intro e he
    simp [edgeIn,he]
  have unique : ((labels rs).dedup.length == (labels rs).length) = true := by
    simp [List.dedup_eq_self.mpr simple]
  exact Bool.and_eq_true_iff.mpr ⟨unique,Bool.and_eq_true_iff.mpr ⟨allPresent,allPresent⟩⟩

private theorem left_sublist (rs : Edges) : (left rs).Sublist (labels rs) := by
  induction rs with
  | nil => exact .slnil
  | cons e rs ih =>
    exact .cons_cons e.1 (.cons e.2 ih)

theorem original_clique (rs : Edges) (simple : (labels rs).Nodup) (weights : Edges) (limit : Nat) :
    CoverEliminate.Order.Interface.Clique (erase (CoverEliminate.compile ((graph rs,weights),limit))) (left rs) := by
  refine ⟨(left_sublist rs).nodup simple,?_⟩
  intro x hx y hy
  by_cases eq : x = y
  · subst y
    have present : x ∈ vertices (graph rs) := graph_vertices.mpr (labels_left hx)
    have table : vertexTable weights x ∈ CoverEliminate.compile ((graph rs,weights),limit) :=
      List.mem_append_left _ (List.mem_map_of_mem present)
    refine ⟨(vertexTable weights x).1, List.mem_map_of_mem (f := Prod.fst) table,?_⟩
    simp [vertexTable,tableOf]
  · have edge : (x,y) ∈ graph rs := List.mem_append_left rs
      (List.mem_append_left (lane (right rs)) (mem_lane.mpr ⟨hx,hy,eq⟩))
    have table : edgeTable limit (x,y) ∈ CoverEliminate.compile ((graph rs,weights),limit) :=
      List.mem_append_right _ (List.mem_map_of_mem edge)
    refine ⟨(edgeTable limit (x,y)).1,List.mem_map_of_mem (f := Prod.fst) table,?_⟩
    simp [edgeTable,tableOf]

theorem direct_schedule_refuses {rs : Edges} (simple : (labels rs).Nodup) {w b : Nat}
    (large : w + 1 < rs.length) (weights : Edges) (order : List Nat) :
    ¬Schedules w (erase (CoverEliminate.compile ((graph rs,weights),b))) order :=
  CoverEliminate.Order.Interface.clique_blocks_schedule (by simpa [left] using large)
    (original_clique rs simple weights b)

theorem family_available {rs : Edges} (simple : (labels rs).Nodup) (weights : Edges) (limit : Nat) :
    (run ((graph rs,weights),limit)).isSome = true :=
  run_available (check_self simple)

def taggedRungs (n : Nat) : Edges := (List.range n).map (fun i => (2*i,2*i+1))

theorem taggedRungs_labels (n : Nat) : labels (taggedRungs n) = List.range (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have expanded : taggedRungs (n+1) = taggedRungs n ++ [(2*n,2*n+1)] := by
      simp [taggedRungs,List.range_succ]
    rw [expanded,labels,List.flatMap_append,← labels,ih]
    rw [show 2*(n+1) = (2*n+1)+1 by omega, List.range_succ,List.range_succ]
    simp

theorem tagged_family (n : Nat) (weights : Edges) (limit width : Nat) (large : width + 1 < n) :
    (run ((graph (taggedRungs n),weights),limit)).isSome = true ∧
      ∀ order, ¬Schedules width (erase (CoverEliminate.compile ((graph (taggedRungs n),weights),limit))) order := by
  have simple : (labels (taggedRungs n)).Nodup := by rw [taggedRungs_labels]; exact List.nodup_range
  exact ⟨family_available simple weights limit,
    fun order => direct_schedule_refuses simple (by simpa [taggedRungs] using large) weights order⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs
