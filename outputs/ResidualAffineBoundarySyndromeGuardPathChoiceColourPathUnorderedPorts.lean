import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathUnorderedInputs

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered

open Cslib.Logic.PL
open ColourApexFold (Graph Edge adjacent)
open ColourApexFold.ApexLift (bound below_bound)
open ColourApexFold.LargeGirthPadding
  (fragment image image_zero image_last image_private image_high_unique image_low_port
    original_bound vertex_image kept_vertex link_cases linked_image offset)
open ColourApexFold.SquareParityPadding (original)
open ColourApexFold.DegreeAttachment (source_adjacent old_adjacent_exact)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def innerSlot (left : Bool) : Nat := if left then 10 else 1
def outerSlot (left : Bool) : Nat := if left then 0 else 22
def probe (limit i : Nat) (left : Bool) : Nat := limit+21*i+(innerSlot left-1)
def endpoint (e : Edge) (left : Bool) : Nat := if left then e.1 else e.2

private theorem fold_max_member (xs : List Nat) (start : Nat) :
    xs.foldl max start ∈ start :: xs := by
  induction xs generalizing start with
  | nil => simp
  | cons x xs ih =>
    change xs.foldl max (max start x) ∈ start::x::xs
    rcases List.mem_cons.mp (ih (max start x)) with first | tail
    · rw [first]
      by_cases h : start ≤ x
      · simp [max_eq_right h]
      · simp [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge h))]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)

theorem bound_source (bs : Bank) : ∃ v ∈ (graph bs).1,bound (graph bs) = v+1 := by
  let m := (graph bs).1.foldl max 0
  have inside : m ∈ (graph bs).1 := by
    rcases List.mem_cons.mp (fold_max_member (graph bs).1 0) with eq | listed
    · change m = 0 at eq
      rw [eq]
      exact point_in_graph bs
    · exact listed
  exact ⟨m,inside,rfl⟩

private theorem bound_le_spaced (bs : Bank) : bound (graph bs) ≤ bound (spaced bs) := by
  obtain ⟨v,used,eq⟩ := bound_source bs
  rw [eq]
  exact below_bound (kept_vertex used)

theorem probe_image (g : Graph) (i : Nat) (left : Bool) :
    probe (bound g) i left = image g i (innerSlot left) := by
  rw [image_private (by cases left <;> decide) (by cases left <;> decide)]
  rfl

private theorem probe_slot (left : Bool) : innerSlot left < 23 := by cases left <;> decide

private theorem selected_port (g : Graph) (i : Nat) (left : Bool) :
    image g i (outerSlot left) = endpoint (original g i) left := by
  cases left
  · exact image_last g i
  · exact image_zero g i

private theorem unique_fragment_port (left : Bool) {v : Nat} (port : v = 0 ∨ v = 22) :
    adjacent fragment (innerSlot left) v = true ↔ v = outerSlot left := by
  rcases port with rfl | rfl <;> cases left <;> decide +kernel

theorem old_neighbour_exact (bs : Bank) (i : Nat) (inside : i < (edges bs).length)
    (left : Bool) (v : Nat) (low : v < bound (graph bs)) :
    adjacent (hardGraph bs) (probe (bound (graph bs)) i left) v = true ↔
      v = endpoint (original (graph bs) i) left := by
  have probeIn : image (graph bs) i (innerSlot left) ∈ (spaced bs).1 :=
    vertex_image (scope bs) inside (probe_slot left)
  have highProbe : bound (graph bs) ≤ image (graph bs) i (innerSlot left) := by
    rw [← probe_image]
    unfold probe
    omega
  rw [probe_image,hardGraph,old_adjacent_exact (below_bound probeIn) (low.trans_le (bound_le_spaced bs))]
  constructor
  · intro linked
    obtain ⟨j,valid,u,w,hu,hw,edge,which,where_v⟩ := link_cases linked
    obtain ⟨rfl,rfl⟩ := image_high_unique (scope bs) inside valid (probe_slot left) hu highProbe which
    have choices := image_low_port (scope bs) inside hw (where_v ▸ low)
    have picked := (unique_fragment_port left choices).mp edge
    rw [where_v,picked,selected_port]
  · intro same
    rw [same,← selected_port]
    apply linked_image inside
    exact (unique_fragment_port left (by cases left <;> simp [outerSlot])).mpr rfl

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery.Unordered
