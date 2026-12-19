
import DirectShapeCoverage

namespace CanonicalResidual.Coverage.DisjointShape

open ConflictTransversal ConflictTransversal.ClassRelaxation DirectShape

def merge (g h : Instance Vertex) : Instance Vertex := (g.1 ++ h.1,g.2 ++ h.2)

private theorem side {g : Instance Vertex} (b : Bounded g) {v w : Vertex}
    (edge : Adjacent g.2 v w) : v ∈ g.1.flatten ∧ w ∈ g.1.flatten := by
  rcases edge with e | e
  · exact b.endpoints _ e
  · exact (b.endpoints _ e).symm

private theorem adjacent_merge {g h : Instance Vertex} {v w : Vertex} :
    Adjacent (merge g h).2 v w ↔ Adjacent g.2 v w ∨ Adjacent h.2 v w := by
  simp only [merge,Adjacent,List.mem_append]
  tauto

theorem bounded_merge {g h : Instance Vertex} (bg : Bounded g) (bh : Bounded h)
    (apart : g.1.flatten.Disjoint h.1.flatten) : Bounded (merge g h) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro B inUnion
    rcases List.mem_append.mp inUnion with left | right
    · exact bg.width _ left
    · exact bh.width _ right
  · simpa only [merge,List.flatten_append] using List.nodup_append.mpr ⟨bg.partition,bh.partition,fun _ ha _ hb eq => (List.disjoint_left.mp apart) ha (eq.symm ▸ hb)⟩
  · intro e used
    have either : e ∈ g.2 ∨ e ∈ h.2 := List.mem_append.mp used
    simp only [merge,List.flatten_append,List.mem_append]
    exact either.elim (fun a => ⟨.inl (bg.endpoints _ a).1,.inl (bg.endpoints _ a).2⟩)
      (fun a => ⟨.inr (bh.endpoints _ a).1,.inr (bh.endpoints _ a).2⟩)
  · intro v
    by_cases gv : v ∈ g.1.flatten
    · obtain ⟨ns,n,hit⟩ := bg.degree v
      exact ⟨ns,n,fun w e => (adjacent_merge.mp e).elim (hit w)
        (fun h => ((List.disjoint_left.mp apart) gv (side bh h).1).elim)⟩
    · obtain ⟨ns,n,hit⟩ := bh.degree v
      exact ⟨ns,n,fun w e => (adjacent_merge.mp e).elim
        (fun h => (gv (side bg h).1).elim) (hit w)⟩

private theorem small_side {g h : Instance Vertex} (bg : Bounded g) (bh : Bounded h)
    (apart : g.1.flatten.Disjoint h.1.flatten) (sg : SmallComponents g) {v : Vertex}
    (used : v ∈ g.1.flatten) :
    ∃ C : List Vertex, v ∈ C ∧ C.length ≤ 3 ∧
      ∀ x ∈ C, ∀ y, Adjacent (merge g h).2 x y → y ∈ C := by
  obtain ⟨C,inC,sz,closed⟩ := sg v
  let active := C.filter g.1.flatten.contains
  have mem {x : Vertex} : x ∈ active ↔ x ∈ C ∧ x ∈ g.1.flatten := by
    simp only [active,List.mem_filter,List.contains_iff_mem]
  refine ⟨active,mem.mpr ⟨inC,used⟩,(List.length_filter_le _ _).trans sz,?_⟩
  intro x hx y edge
  obtain ⟨hc,here⟩ := mem.mp hx
  rcases adjacent_merge.mp edge with a | b
  · exact mem.mpr ⟨closed x hc y a,(side bg a).2⟩
  · exact ((List.disjoint_left.mp apart) here (side bh b).1).elim

theorem small_merge {g h : Instance Vertex} (bg : Bounded g) (bh : Bounded h)
    (apart : g.1.flatten.Disjoint h.1.flatten) (sg : SmallComponents g) (sh : SmallComponents h) :
    SmallComponents (merge g h) := by
  intro v
  by_cases gv : v ∈ g.1.flatten
  · exact small_side bg bh apart sg gv
  · by_cases hv : v ∈ h.1.flatten
    · obtain ⟨C,start,sz,closed⟩ := small_side bh bg apart.symm sh hv
      exact ⟨C,start,sz,fun x hx y edge =>
        closed x hx y (adjacent_merge.mpr (Or.symm (adjacent_merge.mp edge)))⟩
    · refine ⟨[v],by simp,by simp,?_⟩
      intro x hx y edge
      obtain rfl := List.mem_singleton.mp hx
      exact (adjacent_merge.mp edge).elim (fun a => (gv (side bg a).1).elim)
        (fun b => (hv (side bh b).1).elim)

theorem shape_merge {g h : Instance Vertex} (apart : g.1.flatten.Disjoint h.1.flatten)
    (left : ∃ labels : Labels, Shape (g,labels)) (right : ∃ labels : Labels, Shape (h,labels)) :
    ∃ labels : Labels, Shape (merge g h,labels) := by
  obtain ⟨bg,sg⟩ := shape_iff.mp left
  obtain ⟨bh,sh⟩ := shape_iff.mp right
  exact shape_iff.mpr ⟨bounded_merge bg bh apart,small_merge bg bh apart sg sh⟩


def mapGraph (f : Vertex → Vertex) (g : Instance Vertex) : Instance Vertex :=
  (g.1.map (List.map f),g.2.map (fun e => (f e.1,f e.2)))

private theorem flatten_map (f : Vertex → Vertex) (g : Instance Vertex) :
    (mapGraph f g).1.flatten = g.1.flatten.map f := by
  simp [mapGraph,List.map_flatten]

private theorem map_adj {f : Vertex → Vertex} (inj : Function.Injective f)
    {g : Instance Vertex} {v w : Vertex} :
    Adjacent (mapGraph f g).2 (f v) (f w) ↔ Adjacent g.2 v w := by
  have directed (a b : Vertex) : (f a,f b) ∈ (mapGraph f g).2 ↔ (a,b) ∈ g.2 := by
    constructor
    · intro used
      obtain ⟨e,he,eq⟩ := List.mem_map.mp used
      have same : e = (a,b) := Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
      exact same ▸ he
    · exact fun used => List.mem_map_of_mem (f := fun e => (f e.1,f e.2)) used
  exact or_congr (directed v w) (directed w v)

private theorem neighbor_preimage {f : Vertex → Vertex} (inj : Function.Injective f)
    {g : Instance Vertex} {v w : Vertex} (edge : Adjacent (mapGraph f g).2 (f v) w) :
    ∃ z, w = f z ∧ Adjacent g.2 v z := by
  rcases edge with a | b
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp a
    have first : e.1 = v := inj (congrArg Prod.fst eq)
    have same : e = (v,e.2) := Prod.ext first rfl
    exact ⟨e.2,(congrArg Prod.snd eq).symm,.inl (same ▸ he)⟩
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp b
    have second : e.2 = v := inj (congrArg Prod.snd eq)
    have same : e = (e.1,v) := Prod.ext rfl second
    exact ⟨e.1,(congrArg Prod.fst eq).symm,.inr (same ▸ he)⟩

theorem map_bounded {f : Vertex → Vertex} (inj : Function.Injective f)
    {g : Instance Vertex} (b : Bounded g) : Bounded (mapGraph f g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro B hs
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hs
    simpa only [List.length_map] using b.width _ hA
  · rw [flatten_map]
    exact b.partition.map inj
  · intro e used
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp used
    rw [flatten_map]
    exact ⟨List.mem_map_of_mem (b.endpoints a h).1,List.mem_map_of_mem (b.endpoints a h).2⟩
  · classical
    intro v
    by_cases pre : ∃ u, v = f u
    · obtain ⟨u,rfl⟩ := pre
      obtain ⟨ns,sz,complete⟩ := b.degree u
      refine ⟨ns.map f,by simpa using sz,?_⟩
      intro w edge
      obtain ⟨x,rfl,hit⟩ := neighbor_preimage inj edge
      exact List.mem_map_of_mem (complete x hit)
    · refine ⟨[],by simp,?_⟩
      intro w edge
      rcases edge with l | r
      · obtain ⟨e,_,eq⟩ := List.mem_map.mp l
        exact (pre ⟨e.1,(congrArg Prod.fst eq).symm⟩).elim
      · obtain ⟨e,_,eq⟩ := List.mem_map.mp r
        exact (pre ⟨e.2,(congrArg Prod.snd eq).symm⟩).elim

theorem map_small {f : Vertex → Vertex} (inj : Function.Injective f)
    {g : Instance Vertex} (s : SmallComponents g) : SmallComponents (mapGraph f g) := by
  classical
  intro v
  by_cases pre : ∃ u, v = f u
  · obtain ⟨u,rfl⟩ := pre
    obtain ⟨C,hu,sz,closed⟩ := s u
    refine ⟨C.map f,List.mem_map_of_mem hu,by simpa using sz,?_⟩
    intro x hx y edge
    obtain ⟨xx,hxx,rfl⟩ := List.mem_map.mp hx
    obtain ⟨yy,rfl,hit⟩ := neighbor_preimage inj edge
    exact List.mem_map_of_mem (closed xx hxx yy hit)
  · refine ⟨[v],by simp,by simp,?_⟩
    intro x hx y edge
    obtain rfl := List.mem_singleton.mp hx
    rcases edge with l | r
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp l
      exact (pre ⟨e.1,(congrArg Prod.fst eq).symm⟩).elim
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp r
      exact (pre ⟨e.2,(congrArg Prod.snd eq).symm⟩).elim

theorem map_shape {f : Vertex → Vertex} (inj : Function.Injective f) {g : Instance Vertex}
    (covered : ∃ labels : Labels, Shape (g,labels)) :
    ∃ labels : Labels, Shape (mapGraph f g,labels) := by
  obtain ⟨b,s⟩ := shape_iff.mp covered
  exact shape_iff.mpr ⟨map_bounded inj b,map_small inj s⟩

end CanonicalResidual.Coverage.DisjointShape


