import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierComponents

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Components

open Merge (Arc Walk)
open SignedSharing (Triple Form)

private theorem sorted_endpoints {r : Triple} {x y : Nat} (hx : x ∈ Pivot.rowNames r)
    (hy : y ∈ Pivot.rowNames r) :
    (edge x y).1 ∈ Pivot.rowNames r ∧ (edge x y).2 ∈ Pivot.rowNames r := by
  rcases Nat.le_total x y with h | h
  · simpa only [edge,min_eq_left h,max_eq_right h] using And.intro hx hy
  · simpa only [edge,min_eq_right h,max_eq_left h] using And.intro hy hx

private theorem row_edge_names {r : Triple} {e : Link} (used : e ∈ rowEdges r) :
    e.1 ∈ Pivot.rowNames r ∧ e.2 ∈ Pivot.rowNames r := by
  simp only [rowEdges,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with left | right
  · simpa only [left] using (sorted_endpoints (r := r) (x := r.1) (y := r.2.1)
      (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames]))
  · simpa only [right] using (sorted_endpoints (r := r) (x := r.1) (y := r.2.2)
      (by simp [Pivot.rowNames]) (by simp [Pivot.rowNames]))

private theorem primal_edge_names {f : Form} {e : Link} (used : e ∈ Ports.primal f) :
    ∃ r ∈ f, e.1 ∈ Pivot.rowNames r ∧ e.2 ∈ Pivot.rowNames r := by
  have origin := (List.mem_filter.mp (List.mem_dedup.mp used)).1
  obtain ⟨r,live,one⟩ := List.mem_flatMap.mp origin
  have names := row_edge_names one
  rcases List.mem_append.mp live with old | rotated
  · exact ⟨r,old,names⟩
  · obtain ⟨initial,present,rfl⟩ := List.mem_map.mp rotated
    exact ⟨initial,present,by simpa [Ports.rotate,Pivot.rowNames,or_comm,or_assoc,or_left_comm] using names⟩

theorem interior_edge_row {q : Query} {x y : Nat} (on : Arc (Ports.interiorGraph q.1 q.2) x y) :
    (x ≠ q.2.1 ∧ x ≠ q.2.2) ∧ (y ≠ q.2.1 ∧ y ≠ q.2.2) ∧
      ∃ r ∈ q.1, x ∈ Pivot.rowNames r ∧ y ∈ Pivot.rowNames r := by
  have side {u v : Nat} (used : (u,v) ∈ Ports.interiorGraph q.1 q.2) :
      (u ≠ q.2.1 ∧ u ≠ q.2.2) ∧ (v ≠ q.2.1 ∧ v ≠ q.2.2) ∧
        ∃ r ∈ q.1, u ∈ Pivot.rowNames r ∧ v ∈ Pivot.rowNames r := by
    obtain ⟨mid,hiU,hiV⟩ := Branch.mem_withoutVertex.mp used
    obtain ⟨whole,loU,loV⟩ := Branch.mem_withoutVertex.mp mid
    exact ⟨⟨loU,hiU⟩,⟨loV,hiV⟩,primal_edge_names whole⟩
  rcases on with forward | backward
  · exact side forward
  · obtain ⟨a,b,r,used,uv⟩ := side backward
    exact ⟨b,a,r,used,uv.symm⟩

theorem part_tag_constant {α : Type} (q : Query) (tag : Nat → α)
    (preserved : ∀ r ∈ q.1, ∀ x ∈ Pivot.rowNames r, ∀ y ∈ Pivot.rowNames r,
      x ≠ q.2.1 → x ≠ q.2.2 → y ≠ q.2.1 → y ≠ q.2.2 → tag x = tag y)
    {region : List Nat} (used : region ∈ Ports.parts q.1 q.2) :
    ∃ seed ∈ Ports.interiorNames q.1 q.2, ∀ v ∈ region, tag v = tag seed := by
  obtain ⟨seed,known,rfl⟩ := Ports.parts_exact.mp used
  refine ⟨seed,known,fun v seen => ?_⟩
  have path := (Ports.flood_exact.mp seen).2
  have along {x y : Nat} (arc : Arc (Ports.interiorGraph q.1 q.2) x y) : tag x = tag y := by
    obtain ⟨a,b,r,inside,hx,hy⟩ := interior_edge_row arc
    exact preserved r inside x hx y hy a.1 a.2 b.1 b.2
  exact (Merge.walk_eq tag (fun _ _ => along) path).symm

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Components
