import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedExtension
import ResidualPolarityChange

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Triple Source rowHolds)
open NAE (Hypergraph ThreeUniform Mixed Coloring)
open SignedPropagationSubstitution (signedValue)

def MinorityCenter (c : Nat → Bool) (r : Triple) : Prop :=
  c r.1 ≠ c r.2.1 ∧ c r.2.1 = c r.2.2

private theorem mixed_triple (c : Nat → Bool) (x y z : Nat) :
    Mixed {x,y,z} c ↔
      (c x = true ∨ c y = true ∨ c z = true) ∧
      (c x = false ∨ c y = false ∨ c z = false) := by
  have seen (b : Bool) : (∃ a ∈ ({x,y,z} : Finset Nat), c a = b) ↔
      c x = b ∨ c y = b ∨ c z = b := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨v,rfl | rfl | rfl,yes⟩
      · exact Or.inl yes
      · exact Or.inr (Or.inl yes)
      · exact Or.inr (Or.inr yes)
    · rintro (yes | yes | yes)
      · exact ⟨x,Or.inl rfl,yes⟩
      · exact ⟨y,Or.inr (Or.inl rfl),yes⟩
      · exact ⟨z,Or.inr (Or.inr rfl),yes⟩
  constructor
  · rintro ⟨u,hu,v,hv,yes,no⟩
    exact ⟨(seen true).mp ⟨u,hu,yes⟩,(seen false).mp ⟨v,hv,no⟩⟩
  · rintro ⟨yes,no⟩
    obtain ⟨u,hu,on⟩ := (seen true).mpr yes
    obtain ⟨v,hv,off⟩ := (seen false).mpr no
    exact ⟨u,hu,v,hv,on,off⟩

private theorem edge_has_orientation {e : Finset Nat} (size : e.card = 3)
    {c : Nat → Bool} (mixed : Mixed e c) :
    ∃ r : Triple, (Names r).toFinset = e ∧ MinorityCenter c r := by
  obtain ⟨x,y,z,_,_,_,rfl⟩ := Finset.card_eq_three.mp size
  obtain ⟨on,off⟩ := (mixed_triple c x y z).mp mixed
  have xy : (Names (x,y,z)).toFinset = ({x,y,z} : Finset Nat) := by
    ext v
    simp [Names,Pivot.rowNames]
  have yx : (Names (y,x,z)).toFinset = ({x,y,z} : Finset Nat) := by
    ext v
    simp [Names,Pivot.rowNames,or_left_comm]
  have zx : (Names (z,x,y)).toFinset = ({x,y,z} : Finset Nat) := by
    ext v
    simp [Names,Pivot.rowNames,or_left_comm,or_comm]
  cases hx : c x <;> cases hy : c y <;> cases hz : c z
  · simp [hx,hy,hz] at on
  · exact ⟨(z,x,y),zx,by simp [MinorityCenter,hx,hy,hz]⟩
  · exact ⟨(y,x,z),yx,by simp [MinorityCenter,hx,hy,hz]⟩
  · exact ⟨(x,y,z),xy,by simp [MinorityCenter,hx,hy,hz]⟩
  · exact ⟨(x,y,z),xy,by simp [MinorityCenter,hx,hy,hz]⟩
  · exact ⟨(y,x,z),yx,by simp [MinorityCenter,hx,hy,hz]⟩
  · exact ⟨(z,x,y),zx,by simp [MinorityCenter,hx,hy,hz]⟩
  · simp [hx,hy,hz] at off

theorem find_minority_orientation {edges : Hypergraph} (size : ThreeUniform edges)
    {c : Nat → Bool} (color : Coloring edges c) :
    ∃ orient : Finset Nat → Triple, Supports edges orient ∧ ∀ e ∈ edges, MinorityCenter c (orient e) := by
  classical
  have every (e : Finset Nat) : ∃ r : Triple, e ∈ edges →
      (Names r).toFinset = e ∧ MinorityCenter c r := by
    by_cases live : e ∈ edges
    · obtain ⟨r,h⟩ := edge_has_orientation (size e live) (color e live)
      exact ⟨r,fun _ => h⟩
    · exact ⟨(0,0,0),fun bad => (live bad).elim⟩
  choose orient aligned using every
  exact ⟨orient,fun e he => (aligned e he).1,fun e he => (aligned e he).2⟩

private theorem minority_exact {c a : Nat → Bool} {r : Triple} {e : Finset Nat}
    (names : (Names r).toFinset = e) (center : MinorityCenter c r) :
    rowHolds r a ↔ Mixed e (PolarityChange.assignment c a) := by
  obtain ⟨x,y,z⟩ := r
  have edge : e = ({x,y,z} : Finset Nat) := names.symm.trans (by
    ext v
    simp [Names,Pivot.rowNames])
  rw [edge,mixed_triple]
  change c x ≠ c y ∧ c y = c z at center
  change (a x = a y ∨ a x = a z) ↔ _
  cases hx : c x <;> cases hy : c y
  · exact (center.1 (hx.trans hy.symm)).elim
  · have hz : c z = true := center.2.symm.trans hy
    cases ax : a x <;> cases ay : a y <;> cases az : a z <;>
      simp [PolarityChange.assignment,signedValue,hx,hy,hz,ax,ay,az]
  · have hz : c z = false := center.2.symm.trans hy
    cases ax : a x <;> cases ay : a y <;> cases az : a z <;>
      simp [PolarityChange.assignment,signedValue,hx,hy,hz,ax,ay,az]
  · exact (center.1 (hx.trans hy.symm)).elim

theorem oriented_coloring_exact {edges : Hypergraph} {orient : Finset Nat → Triple}
    {c : Nat → Bool} (shape : Supports edges orient) (centers : ∀ e ∈ edges, MinorityCenter c (orient e))
    (a : Nat → Bool) :
    Source (orientedRows edges orient) a ↔ Coloring edges (PolarityChange.assignment c a) := by
  rw [source_oriented]
  constructor
  · intro model e he
    exact (minority_exact (shape e he) (centers e he)).mp (model e he)
  · intro model e he
    exact (minority_exact (shape e he) (centers e he)).mpr (model e he)

theorem find_orientation_away (edges : Hypergraph) (size : ThreeUniform edges) (u : Nat) :
    ∃ orient : Finset Nat → Triple, Supports edges orient ∧ ∀ e ∈ edges, (orient e).1 ≠ u := by
  classical
  have every (e : Finset Nat) : ∃ r : Triple, e ∈ edges →
      (Names r).toFinset = e ∧ r.1 ≠ u := by
    by_cases he : e ∈ edges
    · obtain ⟨x,y,z,xy,_,_,rfl⟩ := Finset.card_eq_three.mp (size e he)
      by_cases yes : x = u
      · have yOff : y ≠ u := fun shows => xy (yes.trans shows.symm)
        refine ⟨(y,x,z),fun _ => ⟨?_,yOff⟩⟩
        ext v
        simp [Names,Pivot.rowNames,or_left_comm]
      · refine ⟨(x,y,z),fun _ => ⟨?_,yes⟩⟩
        ext v
        simp [Names,Pivot.rowNames]
    · exact ⟨(0,0,0),fun bad => (he bad).elim⟩
  choose orient keeps using every
  exact ⟨orient,fun e he => (keeps e he).1,fun e he => (keeps e he).2⟩

theorem orientation_away_model {edges : Hypergraph} {orient : Finset Nat → Triple} {u : Nat}
    (size : ThreeUniform edges) (shape : Supports edges orient) (away : ∀ e ∈ edges,(orient e).1 ≠ u) :
    Source (orientedRows edges orient) (fun n => n == u) := by
  apply source_oriented.mpr
  intro e he
  have nd := oriented_nodup size shape he
  have off := away e he
  rcases eq : orient e with ⟨x,y,z⟩
  rw [eq] at nd off
  have ne : y ≠ z := by
    simpa [Names,Pivot.rowNames,List.nodup_cons] using (List.nodup_cons.mp
      (show [x,y,z].Nodup from nd)).2
  change (x == u) = (y == u) ∨ (x == u) = (z == u)
  by_cases left : y = u
  · have right : z ≠ u := fun eq' => ne (left.trans eq'.symm)
    exact Or.inr (by simp [off,right])
  · exact Or.inl (by simp [off,left])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
