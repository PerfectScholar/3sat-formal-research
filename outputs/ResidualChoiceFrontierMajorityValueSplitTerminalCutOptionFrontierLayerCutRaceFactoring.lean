import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRaceBarrierSize
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierComponentsGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

open SignedSharing (Form Triple)
open Dominance.Checkpoint (input groupedInput grouped_perm)
set_option maxHeartbeats 1500000

def blockName (i k : Nat) : Nat := 5*i+2+k

def blockRows (i : Nat) : Form :=
  [(blockName i 0,blockName i 1,blockName i 2),
    (blockName i 3,blockName i 0,blockName i 1),
    (blockName i 4,blockName i 0,blockName i 2)]

theorem base_row_block {n : Nat} {r : Triple} (used : r ∈ (input n).1) :
    ∃ i < n, r ∈ blockRows i := by
  have recorded := (grouped_perm n).symm.subset used
  change r ∈ (List.range n).flatMap blockRows at recorded
  obtain ⟨i,hi,label⟩ := List.mem_flatMap.mp recorded
  exact ⟨i,List.mem_range.mp hi,label⟩

private def tag (v : Nat) : Nat := (v-2)/5

theorem block_names {i : Nat} {r : Triple} (used : r ∈ blockRows i) {v : Nat}
    (inRow : v ∈ Pivot.rowNames r) : ∃ k < 5, v = blockName i k := by
  simp only [blockRows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;>
    (simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at inRow;
      rcases inRow with rfl | rfl | rfl <;> first
        | exact ⟨0,by decide,rfl⟩
        | exact ⟨1,by decide,rfl⟩
        | exact ⟨2,by decide,rfl⟩
        | exact ⟨3,by decide,rfl⟩
        | exact ⟨4,by decide,rfl⟩)

private theorem block_tag {i : Nat} {r : Triple} (used : r ∈ blockRows i) {v : Nat}
    (inRow : v ∈ Pivot.rowNames r) : tag v = i := by
  obtain ⟨k,hi,rfl⟩ := block_names used inRow
  unfold tag blockName
  omega

private theorem extras_tag {n : Nat} {r : Triple} (used : r ∈ (extras n).1) {v : Nat}
    (inRow : v ∈ Pivot.rowNames r) (notZero : v ≠ 0) (notOne : v ≠ 1) : tag v = n := by
  simp only [extras,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;>
    (simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at inRow;
      rcases inRow with rfl | rfl | rfl <;>
        first | contradiction | (dsimp [tag,firstExtra,secondExtra]; omega))

private theorem flatMap_single {xs : List Nat} (unique : xs.Nodup) (rs : Nat → Form) (t : Nat)
    (others : ∀ i ∈ xs, i ≠ t → rs i = []) :
    (xs.flatMap rs).length ≤ (rs t).length := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨fresh,noTies⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.length_append]
    by_cases atHead : head = t
    · subst head
      have empty : tail.flatMap rs = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro i hi
        exact others i (List.mem_cons_of_mem _ hi) (fun eq => fresh (eq ▸ hi))
      simp [empty]
    · rw [others _ List.mem_cons_self atHead]
      simpa only [List.length_nil,Nat.zero_add] using
        ih noTies (fun i hi => others i (List.mem_cons_of_mem _ hi))

theorem combined_part_size {n : Nat} {part : List Nat} (used : part ∈ Ports.parts (combined n).1 (combined n).2) :
    (Ports.body (combined n).1 part).length ≤ 3 := by
  have preserved {r : Triple} (inCombined : r ∈ (combined n).1) {x y : Nat}
      (hx : x ∈ Pivot.rowNames r) (hy : y ∈ Pivot.rowNames r)
      (h0 : x ≠ 0) (h1 : x ≠ 1) (y0 : y ≠ 0) (y1 : y ≠ 1) : tag x = tag y := by
    rcases List.mem_append.mp inCombined with base | added
    · obtain ⟨i,_,inside⟩ := base_row_block base
      exact (block_tag inside hx).trans (block_tag inside hy).symm
    · exact (extras_tag added hx h0 h1).trans (extras_tag added hy y0 y1).symm
  obtain ⟨seed,_,same⟩ := Components.part_tag_constant (combined n) tag
    (fun r hr x hx y hy => preserved hr hx hy) used
  let packet (i : Nat) := (blockRows i).filter (Ports.touches part)
  have packetTag (i : Nat) {r : Triple} (inPacket : r ∈ packet i) : i = tag seed := by
    obtain ⟨inBlock,touched⟩ := List.mem_filter.mp inPacket
    obtain ⟨x,hx,partX⟩ := (Ports.touches_exact ..).mp touched
    exact (block_tag inBlock hx).symm.trans (same x partX)
  have extraTag {r : Triple} (inTail : r ∈ (Ports.body (extras n).1 part)) : n = tag seed := by
    obtain ⟨inExtra,touched⟩ := List.mem_filter.mp inTail
    obtain ⟨x,hx,partX⟩ := (Ports.touches_exact ..).mp touched
    obtain ⟨_,h0,h1⟩ := Ports.parts_interior used partX
    exact (extras_tag inExtra hx h0 h1).symm.trans (same x partX)
  have perm : (combined n).1.Perm ((List.range n).flatMap blockRows ++ (extras n).1) :=
    (grouped_perm n).symm.append_right _
  have size := (perm.filter (Ports.touches part)).length_eq
  change (Ports.body (combined n).1 part).length =
    (((List.range n).flatMap blockRows ++ (extras n).1).filter (Ports.touches part)).length at size
  rw [size,List.filter_append,List.filter_flatMap,List.length_append]
  change ((List.range n).flatMap packet).length + (Ports.body (extras n).1 part).length ≤ 3
  by_cases atTwin : tag seed = n
  · have noBlocks : (List.range n).flatMap packet = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro i hi
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r inPacket
      have smaller := List.mem_range.mp hi
      have eq := (packetTag i inPacket).trans atTwin
      omega
    have short : (Ports.body (extras n).1 part).length ≤ 2 := List.length_filter_le ..
    simp only [noBlocks,List.length_nil,Nat.zero_add]
    exact short.trans (by decide)
  · have empty : Ports.body (extras n).1 part = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      exact fun r hr => atTwin (extraTag hr).symm
    have bound := flatMap_single (xs := List.range n) List.nodup_range packet (tag seed) (fun i _ h =>
      List.eq_nil_iff_forall_not_mem.mpr (fun _ used => h (packetTag i used)))
    rw [empty,List.length_nil,Nat.add_zero]
    exact bound.trans (List.length_filter_le ..)

theorem factored_combined (n : Nat) : Components.solve 8 (combined n) = some true := by
  obtain ⟨answer,ok⟩ := Components.solve_total_at_part_size (q := combined n) (k := 3) (cap := 8) (by decide)
    (fun _ used => combined_part_size used)
  have truth := (Components.solve_sound ok).mpr (combined_pinned n)
  exact truth ▸ ok

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
