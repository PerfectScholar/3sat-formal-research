import ResidualColourTwoPortDiscoveryRun

namespace CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery

def neighbours (g : Graph) (x : Nat) : List Nat :=
  g.1.dedup.filter fun y => y != x && adjacent g x y

theorem mem_neighbours {g : Graph} {x y : Nat} :
    y ∈ neighbours g x ↔ y ∈ g.1 ∧ y ≠ x ∧ adjacent g x y = true := by
  simp only [neighbours,List.mem_filter,List.mem_dedup,Bool.and_eq_true,bne_iff_ne]

theorem enclosure_degree_bound {g : Graph} {e : Edge} {r : List Nat} (closed : Enclosed g e r)
    {x : Nat} (inside : x ∈ r) : (neighbours g x).length ≤ r.length+1 := by
  have covers : neighbours g x ⊆ e.1 :: e.2 :: (r.filter fun y => y != x) := by
    intro y hy
    obtain ⟨listed,distinct,link⟩ := mem_neighbours.mp hy
    simp only [List.mem_cons,List.mem_filter,bne_iff_ne]
    exact (closed.isolated x inside y listed link).imp_right (Or.imp_right (fun h => ⟨h,distinct⟩))
  have bound := List.Nodup.length_le_of_subset ((List.nodup_dedup g.1).filter _) covers
  have smaller : (r.filter fun y => y != x).length < r.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x,inside,by simp⟩
  change (neighbours g x).length ≤ (r.filter fun y => y != x).length+1+1 at bound
  omega

theorem degree_blocks_discovery {cap : Nat} {g : Graph}
    (degree : ∀ x ∈ g.1,cap+2 ≤ (neighbours g x).length) : locate cap g = none := by
  by_contra hit
  obtain ⟨e,r,valid⟩ := (locate_iff cap g).mp hit
  obtain ⟨⟨present,size⟩,closed⟩ := eligibleRegion_exact.mp valid
  cases r with
  | nil => exact present rfl
  | cons x tail =>
    have h : x ∈ x::tail := List.mem_cons_self
    have lower := degree x (closed.contained h)
    have upper := enclosure_degree_bound closed h
    change (x::tail).length ≤ cap at size
    change (neighbours g x).length ≤ (x::tail).length+1 at upper
    omega

theorem degree_forces_fixed {cap : Nat} {g : Graph}
    (degree : ∀ x ∈ g.1,cap+2 ≤ (neighbours g x).length) : step cap g = some g :=
  (step_fixed_iff cap g).mpr (degree_blocks_discovery degree)

end CanonicalResidual.ColourApexFold.TwoPortProjection.Discovery
