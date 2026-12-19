import ResidualColourCrownRecovery

namespace CanonicalResidual.ColourApexFold.CrownRecovery

set_option maxHeartbeats 600000

def renameEdge (e : Nat ↪ Nat) (uv : Edge) : Edge := (e uv.1,e uv.2)

def rename (e : Nat ↪ Nat) (g : Graph) : Graph := (g.1.map e,g.2.map (renameEdge e))

private theorem renamed_edge (e : Nat ↪ Nat) (g : Graph) {u v : Nat} :
    (e u,e v) ∈ (rename e g).2 ↔ (u,v) ∈ g.2 := by
  constructor
  · intro h
    obtain ⟨old,used,eq⟩ := List.mem_map.mp h
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    have same : old = (u,v) := Prod.ext (e.injective left) (e.injective right)
    exact same ▸ used
  · intro h
    exact List.mem_map.mpr ⟨(u,v),h,rfl⟩

theorem rename_adjacent (e : Nat ↪ Nat) (g : Graph) (u v : Nat) :
    adjacent (rename e g) (e u) (e v) = adjacent g u v :=
  Bool.eq_iff_iff.mpr (by simp only [adjacent_iff,renamed_edge])

theorem rename_colourable (e : Nat ↪ Nat) (g : Graph) (k : Nat) : Colourable (rename e g) k ↔ Colourable g k := by
  constructor
  · rintro ⟨paint,proper⟩
    exact ⟨paint ∘ e,fun u hu v hv edge =>
      proper _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv) ((rename_adjacent e g u v).trans edge)⟩
  · rintro ⟨paint,proper⟩
    classical
    let restored (x : Nat) := if h : ∃ v,e v = x then paint h.choose else paint 0
    have atName (u : Nat) : restored (e u) = paint u := by
      let h : ∃ v,e v = e u := ⟨u,rfl⟩
      simpa only [restored,dite_eq_left h] using congrArg paint (e.injective h.choose_spec)
    refine ⟨restored,fun x hx y hy edge => ?_⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    rw [atName,atName]
    exact proper u hu v hv ((rename_adjacent e g u v).symm.trans edge)

theorem rename_neighbours (e : Nat ↪ Nat) (g : Graph) (u : Nat) :
    neighbours (rename e g) (e u) = (neighbours g u).map e := by
  change ((g.1.map e).dedup.filter (adjacent (rename e g) (e u))) = (neighbours g u).map e
  simp [neighbours,List.dedup_map_of_injective e.injective,List.filter_map,Function.comp_def,rename_adjacent]

theorem rename_degree (e : Nat ↪ Nat) (g : Graph) (u : Nat) :
    degree (rename e g) (e u) = degree g u := by simp [degree,rename_neighbours]

theorem rename_minimum (e : Nat ↪ Nat) (g : Graph) : minimum (rename e g) = (minimum g).map e := by
  have table : degreeTable (rename e g) = (degreeTable g).map (fun r => (e r.1,r.2)) := by
    change (g.1.map e).dedup.map (fun v => (v,degree (rename e g) v)) = _
    simp [degreeTable,List.dedup_map_of_injective e.injective,List.map_map,Function.comp_def,rename_degree]
  have score (r : Edge) : isMinimum ((degreeTable g).map (fun p => (e p.1,p.2))) (e r.1,r.2) =
      isMinimum (degreeTable g) r := by simp [isMinimum,Function.comp_def]
  simp only [minimum,table,List.filter_map,Function.comp_def,score,List.map_map]

theorem rename_expand (e : Nat ↪ Nat) (g : Graph) (xs : List Nat) :
    expand (rename e g) (xs.map e) = (expand g xs).map e := by
  change (g.1.map e).dedup.filter (fun v => (xs.map e).any (fun u => adjacent (rename e g) u v)) =
    (expand g xs).map e
  simp [expand,List.dedup_map_of_injective e.injective,List.filter_map,Function.comp_def,rename_adjacent]

theorem rename_layout (e : Nat ↪ Nat) (g : Graph) :
    layout (rename e g) = ((layout g).1.map e,(layout g).2.map e) := by
  have hub (xs : List Nat) : findHub (rename e g) (xs.map e) = (findHub g xs).map e := by
    simp [findHub,rename_expand,List.filter_map,Function.comp_def]
  have rest (xs ys zs : List Nat) : remaining (rename e g) (xs.map e) (ys.map e) (zs.map e) =
      (remaining g xs ys zs).map e := by
    simp [remaining,rename,List.dedup_map_of_injective e.injective,List.filter_map,Function.comp_def]
  simp only [layout,rename_minimum,hub,rename_expand,rest]

theorem rename_representative (e : Nat ↪ Nat) (g : Graph) (p : Layout) (x : Nat) :
    representative (rename e g) (p.1.map e,p.2.map e) (e x) = e (representative g p x) := by
  have share (y : Nat) : shareStem (rename e g) (p.2.map e) (e x) (e y) = shareStem g p.2 x y := by
    simp [shareStem,Function.comp_def,rename_adjacent]
  have test : shareStem (rename e g) (p.2.map e) (e x) ∘ e = shareStem g p.2 x := funext share
  simp only [representative,List.find?_map,test]
  cases (p.1.find? (shareStem g p.2 x)) <;> rfl

theorem rename_compressed_vertices (e : Nat ↪ Nat) (g : Graph) (x : Nat) :
    x ∈ (compress (rename e g)).1 ↔ x ∈ (rename e (compress g)).1 := by
  simp only [compress,compress_vertices,rename_layout]
  change x ∈ (layout g).1.map e ∧ representative (rename e g) ((layout g).1.map e,(layout g).2.map e) x = x ↔
    x ∈ (compressWith g (layout g)).1.map e
  rw [List.mem_map,List.mem_map]
  constructor
  · rintro ⟨⟨u,hu,rfl⟩,stable⟩
    rw [rename_representative] at stable
    exact ⟨u,compress_vertices.mpr ⟨hu,e.injective stable⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨used,stable⟩ := compress_vertices.mp hu
    exact ⟨⟨u,used,rfl⟩,by rw [rename_representative,stable]⟩

theorem rename_compressed_edges (e : Nat ↪ Nat) (g : Graph) (uv : Edge) :
    uv ∈ (compress (rename e g)).2 ↔ uv ∈ (rename e (compress g)).2 := by
  simp only [compress,compress_edge,rename_layout]
  change (∃ p ∈ (induce (rename e g) ((layout g).1.map e)).2,
    uv = (representative (rename e g) ((layout g).1.map e,(layout g).2.map e) p.1,
      representative (rename e g) ((layout g).1.map e,(layout g).2.map e) p.2)) ↔
    uv ∈ (compressWith g (layout g)).2.map (renameEdge e)
  constructor
  · rintro ⟨old,used,rfl⟩
    obtain ⟨edge,left,right⟩ := (induced_edge (p := ((layout g).1.map e,(layout g).2.map e))).mp used
    have mapped : old ∈ g.2.map (renameEdge e) := edge
    obtain ⟨addr,original,rfl⟩ := List.mem_map.mp mapped
    have a : addr.1 ∈ (layout g).1 := by simpa [renameEdge,e.injective.eq_iff] using left
    have b : addr.2 ∈ (layout g).1 := by simpa [renameEdge,e.injective.eq_iff] using right
    refine List.mem_map.mpr ⟨(representative g (layout g) addr.1,representative g (layout g) addr.2),
      compress_edge.mpr ⟨addr,induced_edge.mpr ⟨original,a,b⟩,rfl⟩,?_⟩
    simp [renameEdge,rename_representative]
  · intro present
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp present
    obtain ⟨addr,inside,rfl⟩ := compress_edge.mp used
    obtain ⟨edge,left,right⟩ := induced_edge.mp inside
    have oldEdge : renameEdge e addr ∈ (induce (rename e g) ((layout g).1.map e)).2 :=
      (induced_edge (p := ((layout g).1.map e,(layout g).2.map e))).mpr
        ⟨List.mem_map_of_mem edge,List.mem_map_of_mem left,List.mem_map_of_mem right⟩
    exact ⟨renameEdge e addr,oldEdge,by simp [renameEdge,rename_representative]⟩

theorem renamed_recovery_exact (e : Nat ↪ Nat) (g : Graph) {t : Nat} (wide : 2 < t) (k : Nat) :
    Colourable (compress (rename e (CrownLift.lift t (CrownFrame.frame g)))) k ↔ Colourable g k := by
  let h := CrownLift.lift t (CrownFrame.frame g)
  have commute : Colourable (compress (rename e h)) k ↔ Colourable (rename e (compress h)) k := by
    apply exists_congr
    intro paint
    simp only [Proper,adjacent_iff,rename_compressed_vertices,rename_compressed_edges]
  exact commute.trans ((rename_colourable e (compress h) k).trans (recovered_exact g wide k))

end CanonicalResidual.ColourApexFold.CrownRecovery
