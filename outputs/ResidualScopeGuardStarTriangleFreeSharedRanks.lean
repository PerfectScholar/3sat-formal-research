import ResidualScopeGuardStarTriangleFreeSharedGeometry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

open Cslib.Logic.PL

def samePosition (s t : Site) : Bool := (s.2 == t.2) && ((reads s).1 == (reads t).1)

def classOf (f : CNF Nat) (s : Site) : List Site := (sites f).filter (samePosition s)

def before (s t : Site) : Bool := decide (t.1.2 < s.1.2)

def rank (f : CNF Nat) (s : Site) : Nat := ((classOf f s).filter (before s)).length

def colour (f : CNF Nat) (s : Site) : Nat := 3*rank f s+s.2

private theorem rank_lt_of_before {f : CNF Nat} {s t : Site} (hs : s ∈ sites f)
    (slot : s.2 = t.2) (name : (reads s).1 = (reads t).1) (order : s.1.2 < t.1.2) :
    rank f s < rank f t := by
  have align : classOf f s = classOf f t := by
    unfold classOf
    apply List.filter_congr
    intro r _
    simp [samePosition,slot,name]
  have nested : (classOf f s).filter (before s) =
      ((classOf f t).filter (before t)).filter (before s) := by
    rw [align,List.filter_filter]
    apply List.filter_congr
    intro r _
    by_cases b : r.1.2 < s.1.2
    · simp [before,b,b.trans order]
    · simp [before,b]
  unfold rank
  rw [nested,List.length_filter_lt_length_iff_exists]
  refine ⟨s,?_ ,by simp [before]⟩
  simp [classOf,samePosition,before,hs,slot,name,order]

theorem proper_colour (f : CNF Nat) : Proper f (colour f) := by
  intro s hs t ht diff eq
  obtain ⟨sIn,sSlot⟩ := site_mem.mp hs
  obtain ⟨tIn,tSlot⟩ := site_mem.mp ht
  unfold colour at eq
  have slot : s.2 = t.2 := by omega
  have ranks : rank f s = rank f t := by omega
  refine ⟨fun h => diff (Prod.ext h slot),?_⟩
  intro sameName
  have different : s.1.2 ≠ t.1.2 := fun h =>
    diff (Prod.ext (LinearEncoding.same_index sIn tIn h) slot)
  rcases lt_or_gt_of_ne different with order | order
  · have strict := rank_lt_of_before hs slot sameName order
    omega
  · have strict := rank_lt_of_before ht slot.symm sameName.symm order
    omega

theorem rank_lt_class {f : CNF Nat} {s : Site} (hs : s ∈ sites f) :
    rank f s < (classOf f s).length := by
  unfold rank
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨s,by simp [classOf,samePosition,hs],by simp [before]⟩

theorem palette_length_le {f : CNF Nat} {bound : Nat}
    (occ : ∀ s ∈ sites f,(classOf f s).length ≤ bound) :
    (palette (colour f) f).length ≤ 3*bound := by
  have sub : palette (colour f) f ⊆ List.range (3*bound) := by
    intro c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hc)
    have slot := (site_mem.mp hs).2
    have fit := (rank_lt_class hs).trans_le (occ s hs)
    exact List.mem_range.mpr (by unfold colour; omega)
  have order := List.Nodup.length_le_of_subset (List.nodup_dedup _) sub
  simpa [palette] using order

def compress (g : Padding.Gadget) (f : CNF Nat) : CNF Nat := encode g (colour f) f

theorem compress_shape {g : Padding.Gadget} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    Padding.Shape (compress g f) := encode_shape shape (proper_colour f)

theorem compress_projects {f : CNF Nat} (g : Padding.Gadget) (width : ∀ r ∈ f,r.length = 3) (a : Nat → Bool) :
    (∃ b : Nat → Bool,(compress g f).eval b = true ∧ b ∘ LinearEncoding.original = a) ↔ f.eval a = true :=
  projects g (colour f) width a

theorem compress_rows_le {f : CNF Nat} {bound : Nat} (g : Padding.Gadget)
    (occ : ∀ s ∈ sites f,(classOf f s).length ≤ bound) :
    (compress g f).length ≤ 4*f.length + 3*bound*g.formula.length := by
  rw [compress,encode_rows]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (palette_length_le occ)) _

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads

