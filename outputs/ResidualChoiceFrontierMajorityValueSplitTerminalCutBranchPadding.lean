import ResidualChoiceFrontierMajorityValueSplitTerminalCutBranchCore
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPadding

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch

open Merge (Edges Arc Walk walk_eq)
open SignedSharing (Form Triple)

private theorem edgeNames {r : Triple} {e : Nat × Nat} (live : e ∈ rowEdges r) :
    e.1 ∈ Pivot.rowNames r ∧ e.2 ∈ Pivot.rowNames r := by
  have slots (x y : Nat) (hx : x ∈ Pivot.rowNames r) (hy : y ∈ Pivot.rowNames r) :
      (edge x y).1 ∈ Pivot.rowNames r ∧ (edge x y).2 ∈ Pivot.rowNames r := by
    rcases Nat.le_total x y with xy | yx
    · simpa only [edge,min_eq_left xy,max_eq_right xy] using And.intro hx hy
    · simpa only [edge,min_eq_right yx,max_eq_left yx] using And.intro hy hx
  simp only [rowEdges,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl
  · exact slots _ _ (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames])
  · exact slots _ _ (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames])

private theorem rename_names (g : Nat → Nat) (r : Triple) :
    Pivot.rowNames (Pivot.rename g r) = (Pivot.rowNames r).map g := rfl

private theorem tagDiv (v i : Nat) (small : i < 7) : Pivot.tag v i / 8 = v := by
  unfold Pivot.tag
  omega

private theorem cycleSmall {r : Triple} {i : Nat} (hr : r ∈ Pivot.cycle) (hi : i ∈ Pivot.rowNames r) :
    i < 7 := by
  have check : (Pivot.cycle.all fun r => (Pivot.rowNames r).all fun i => i < 7) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check r hr) i hi)

theorem padded_edge_wall {q : Query} {v : Nat} {e : Nat × Nat}
    (used : e ∈ withoutVertex (support (Pivot.pad q).1) (Pivot.tag v 0)) :
    (e.1 / 8 == v) = (e.2 / 8 == v) := by
  obtain ⟨edgeUsed,notFirst,notSecond⟩ := mem_withoutVertex.mp used
  obtain ⟨inRows,_⟩ := List.mem_filter.mp (List.mem_dedup.mp edgeUsed)
  obtain ⟨r,hr,he⟩ := List.mem_flatMap.mp inRows
  rcases List.mem_append.mp hr with original | attached
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp original
    have ports := edgeNames he
    have outside (n : Nat) (port : n ∈ Pivot.rowNames (Pivot.rename (fun w => Pivot.tag w 0) r))
        (off : n ≠ Pivot.tag v 0) : n / 8 ≠ v := by
      rw [rename_names] at port
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp port
      rw [tagDiv k 0 (by decide)]
      exact fun eq => off (congrArg (fun w => Pivot.tag w 0) eq)
    have a := outside _ ports.1 notFirst
    have b := outside _ ports.2 notSecond
    simp [a,b]
  · obtain ⟨w,_,inside⟩ := List.mem_flatMap.mp attached
    obtain ⟨r,base,rfl⟩ := List.mem_map.mp inside
    have ports := edgeNames he
    have blockAddress (n : Nat) (port : n ∈ Pivot.rowNames (Pivot.rename (Pivot.tag w) r)) :
        n / 8 = w := by
      rw [rename_names] at port
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp port
      exact tagDiv w i (cycleSmall base hi)
    rw [blockAddress _ ports.1,blockAddress _ ports.2]

theorem padded_private_drops (q : Query) (v i : Nat) (nonzero : 0 < i) (small : i < 7) :
    keep (support (Pivot.pad q).1) (Pivot.pad q).2 (Pivot.tag v 0) (Pivot.tag v i) = false := by
  let g := support (Pivot.pad q).1
  let p := Pivot.tag v 0
  let x := Pivot.tag v i
  have apart : x ≠ p := by
    dsimp only [x,p,Pivot.tag]
    omega
  have disconnected (s : Nat) : ¬ Walk (withoutVertex g p) (Pivot.tag s 0) x := by
    intro path
    by_cases same : s = v
    · subst s
      exact apart ((withoutVertex_pivot_isolated g p x).mp path)
    · have invariant (a b : Nat) (arc : Arc (withoutVertex g p) a b) :
          (a / 8 == v) = (b / 8 == v) :=
        arc.elim (fun h => padded_edge_wall (q := q) (v := v) (e := (a,b)) h)
          (fun h => (padded_edge_wall (q := q) (v := v) (e := (b,a)) h).symm)
      have equal := walk_eq (fun y => y / 8 == v) invariant path
      change (Pivot.tag s 0 / 8 == v) = (Pivot.tag v i / 8 == v) at equal
      rw [tagDiv s 0 (by decide),tagDiv v i small] at equal
      simp [same] at equal
  apply Bool.eq_false_iff.mpr
  intro live
  rcases (keep_exact ..).mp live with same | lo | hi
  · exact apart same
  · exact disconnected q.2.1 lo
  · exact disconnected q.2.2 hi

theorem padded_block_drops (q : Query) (v : Nat) {r : Triple} (hr : r ∈ Pivot.block v) :
    keepRow (support (Pivot.pad q).1) (Pivot.pad q).2 (Pivot.tag v 0) r = false := by
  obtain ⟨r,hInside,rfl⟩ := List.mem_map.mp hr
  have check : (Pivot.cycle.all fun r => (Pivot.rowNames r).any fun i => 0 < i) = true := by decide +kernel
  obtain ⟨i,hi,pos⟩ := List.any_eq_true.mp (List.all_eq_true.mp check r hInside)
  have off := padded_private_drops q v i (of_decide_eq_true pos) (cycleSmall hInside hi)
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨a,b,c⟩ := (keepRow_exact ..).mp live
  simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl
  · rw [show keep _ _ _ (Pivot.tag v r.1) = true from a] at off
    contradiction
  · rw [show keep _ _ _ (Pivot.tag v r.2.1) = true from b] at off
    contradiction
  · rw [show keep _ _ _ (Pivot.tag v r.2.2) = true from c] at off
    contradiction

theorem padded_root_available {q : Query} {v : Nat} (used : v ∈ Pivot.names q.1) :
    Pivot.tag v 0 ∈ pivots (Pivot.pad q) := by
  obtain ⟨r,hr,port⟩ := List.mem_flatMap.mp used
  have named : Pivot.tag v 0 ∈ Pivot.names (Pivot.pad q).1 := by
    refine List.mem_flatMap.mpr ⟨Pivot.rename (fun w => Pivot.tag w 0) r,
      List.mem_append_left _ (List.mem_map_of_mem hr),?_⟩
    rw [rename_names]
    exact List.mem_map_of_mem port
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ named)

theorem padded_core_only_original (q : Query) : (core (Pivot.pad q)).1 ⊆
    q.1.map (Pivot.rename (fun w => Pivot.tag w 0)) := by
  intro r live
  have source := (core_sublist (Pivot.pad q)).subset live
  rcases List.mem_append.mp source with fromSource | fromBlock
  · exact fromSource
  · obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp fromBlock
    have passes := core_stable (Pivot.pad q) (Pivot.tag v 0) (padded_root_available hv) r live
    have upward := keepRow_mono (support_mono (core_sublist (Pivot.pad q)).subset) passes
    rw [padded_block_drops q v hr] at upward
    contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Branch
