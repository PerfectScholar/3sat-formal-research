import ResidualColourCrownSideRepairNative
import ResidualWideRelativeColourCrownStoppedObservation

namespace CanonicalResidual.ColourApexFold.CrownSideRepair

open CrownFrame (frame roots stem tip root_in stem_live tip_live center_live)
open CrownLinkFrame (linked stem_neighbours first_tip_neighbours second_tip_neighbours center_neighbours)
open CrownLift (code layer lift adjacent_code live_form live_code WithoutIsolates)
open CrownRecovery (minimum mem_minimum degree neighbours mem_neighbours lift_degree)
open TwoPortProjection.Discovery (mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open WideRelativeCompletion.PairCompatibility.ObservedColour (VertexWalk VertexConnected)

set_option maxHeartbeats 850000

private abbrev path : Graph := ([1,2,4,3],[(1,2),(2,4),(4,3)])

private theorem path_vertex {x : Nat} : x ∈ path.1 ↔ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 3 := by simp

private theorem path_scope : PairQuotient.ScopedEdges path := by
  intro e used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

private theorem path_incident : WithoutIsolates path := by
  intro x hx
  rcases path_vertex.mp hx with rfl | rfl | rfl | rfl
  · exact ⟨2,by decide,by decide⟩
  · exact ⟨1,by decide,by decide⟩
  · exact ⟨3,by decide,by decide⟩
  · exact ⟨4,by decide,by decide⟩

private theorem path_connected : VertexConnected path := by
  have a : VertexWalk path 1 2 := .single (by decide)
  have b : VertexWalk path 1 4 := a.tail (by decide)
  have c : VertexWalk path 1 3 := b.tail (by decide)
  have walk (x : Nat) (hx : x ∈ path.1) : VertexWalk path 1 x := by
    rcases path_vertex.mp hx with rfl | rfl | rfl | rfl
    · exact .refl
    · exact a
    · exact b
    · exact c
  have reverse {x y : Nat} (p : VertexWalk path x y) : VertexWalk path y x := by
    induction p with
    | refl => exact .refl
    | @tail b c _ e ih =>
      have step : VertexWalk path c b := .single ((adjacent_symm ..).trans e)
      exact step.trans ih
  intro x hx y hy
  exact (reverse (walk x hx)).trans (walk y hy)

private theorem first_root (g : Graph) : 0 ∈ roots g := List.mem_cons_self
private theorem second_root (g : Graph) : 1 ∈ roots g := List.mem_cons_of_mem _ List.mem_cons_self

private theorem path_in_linked {g : Graph} {x : Nat} (hx : x ∈ path.1) : x ∈ (linked g).1 := by
  rcases path_vertex.mp hx with rfl | rfl | rfl | rfl
  · exact stem_live (first_root g)
  · exact tip_live (first_root g)
  · exact tip_live (second_root g)
  · exact stem_live (second_root g)

private theorem path_degree {g : Graph} {x : Nat} (hx : x ∈ path.1) : degree (linked g) x = 2 := by
  rcases path_vertex.mp hx with rfl | rfl | rfl | rfl
  · exact CrownLinkFrame.degree_stem (first_root g)
  · exact CrownLinkFrame.degree_first_tip g
  · exact CrownLinkFrame.degree_second_tip g
  · exact CrownLinkFrame.degree_stem (second_root g)

private theorem path_edge_in_linked {g : Graph} {x y : Nat} (edge : adjacent path x y = true) :
    adjacent (linked g) x y = true := by
  have forward {a b : Nat} (used : (a,b) ∈ path.2) : adjacent (linked g) a b = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
    rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact stem_neighbours.mpr ⟨first_root g,.inr rfl⟩
    · exact (first_tip_neighbours (tip_live (second_root g))).mpr (.inr rfl)
    · exact (second_tip_neighbours (stem_live (second_root g))).mpr (.inl rfl)
  exact (adjacent_iff.mp edge).elim forward (fun back => (adjacent_symm ..).trans (forward back))

private theorem path_exits {g : Graph} {x y : Nat} (hx : x ∈ path.1) (hy : y ∈ (linked g).1)
    (edge : adjacent (linked g) x y = true) : y ∈ path.1 ∨ y = 0 := by
  rcases path_vertex.mp hx with rfl | rfl | rfl | rfl
  · rcases ((stem_neighbours (r := 0)).mp edge).2 with h | h <;> simp [h,tip]
  · rcases (first_tip_neighbours hy).mp edge with h | h <;> simp [h,stem,tip]
  · rcases (second_tip_neighbours hy).mp edge with h | h <;> simp [h,stem,tip]
  · rcases ((stem_neighbours (r := 1)).mp edge).2 with h | h <;> simp [h,tip]

private theorem center_degree {g : Graph} {u : Nat} (nonempty : u ∈ g.1) : 3 ≤ degree (linked g) 0 := by
  let trio := [1,3,stem (u+2)]
  have distinct : trio.Nodup := by simp [trio,stem]
  have hit (r : Nat) (hr : r ∈ roots g) : stem r ∈ neighbours (linked g) 0 :=
    mem_neighbours.mpr ⟨stem_live hr,center_neighbours.mpr ⟨r,hr,rfl⟩⟩
  have sub : trio ⊆ neighbours (linked g) 0 := by
    intro x hx
    simp only [trio,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hit 0 (first_root g)
    · exact hit 1 (second_root g)
    · exact hit _ (root_in nonempty)
  exact distinct.length_le_of_subset sub

private theorem center_not_minimum {g : Graph} {u j t : Nat} (nonempty : u ∈ g.1) (wide : 1 < t) (hj : j < t) :
    code 0 j ∉ minimum (lift t (linked g)) := by
  intro m
  have zero : 0 < t := by omega
  have check := (mem_minimum.mp m).2 (code 1 0) (live_code (stem_live (first_root g)) zero)
  rw [lift_degree _ hj,lift_degree _ zero] at check
  have stemDegree : degree (linked g) 1 = 2 := CrownLinkFrame.degree_stem (first_root g)
  rw [stemDegree] at check
  have low : degree (linked g) 0 ≤ 2 := Nat.le_of_mul_le_mul_left check (by omega)
  have high := center_degree nonempty
  omega

private theorem ring_minimum {g : Graph} (incident : WithoutIsolates g) {t x : Nat}
    (hx : x ∈ (lift t path).1) : x ∈ minimum (lift t (linked g)) := by
  obtain ⟨v,hv,i,hi,rfl⟩ := live_form.mp hx
  exact CrownLinkFrame.degree_two_lifts_minimum incident hi (path_in_linked hv) (path_degree hv)

private theorem ring_closed {g : Graph} {u t x y : Nat} (nonempty : u ∈ g.1) (wide : 1 < t)
    (hx : x ∈ (lift t path).1) (hy : y ∈ minimum (lift t (linked g)))
    (edge : adjacent (lift t (linked g)) x y = true) : y ∈ (lift t path).1 := by
  obtain ⟨v,hv,i,hi,rfl⟩ := live_form.mp hx
  obtain ⟨w,hw,j,hj,rfl⟩ := live_form.mp (mem_minimum.mp hy).1
  rcases path_exits hv hw ((adjacent_code hi hj).mp edge).1 with inside | rfl
  · exact live_code inside hj
  · exact (center_not_minimum nonempty wide hj hy).elim

private theorem ring_arc_minimum {g : Graph} {t x y : Nat} (incident : WithoutIsolates g)
    (edge : adjacent (CrownLift.afterDeletion (lift t path) []) x y = true) :
    Merge.Arc (induce (lift t (linked g)) (minimum (lift t (linked g)))).2 x y := by
  have both : x ∈ (lift t path).1 ∧ y ∈ (lift t path).1 := by
    have safe := OnePortPeel.induced_scope (lift t path) ((lift t path).1.filter fun v => !([] : List Nat).contains v)
    have scope := (adjacent_iff.mp edge).elim (safe _) (fun used => (safe _ used).symm)
    exact ⟨(List.mem_filter.mp scope.1).1,(List.mem_filter.mp scope.2).1⟩
  obtain ⟨a,ha,i,hi,rfl⟩ := live_form.mp both.1
  obtain ⟨b,hb,j,hj,rfl⟩ := live_form.mp both.2
  have ltEdge : adjacent (lift t path) (code a i) (code b j) = true :=
    (induced_adjacent (CrownLift.survives_code.mpr ⟨both.1,by simp⟩)
      (CrownLift.survives_code.mpr ⟨both.2,by simp⟩)).symm.trans edge
  obtain ⟨base,off⟩ := (adjacent_code hi hj).mp ltEdge
  exact adjacent_iff.mp ((induced_adjacent (ring_minimum incident both.1) (ring_minimum incident both.2)).trans
    ((adjacent_code hi hj).mpr ⟨path_edge_in_linked base,off⟩))

private theorem least_region_ring {g : Graph} {u t : Nat} (nonempty : u ∈ g.1)
    (incident : WithoutIsolates g) (wide : 2 < t) {x : Nat} :
    x ∈ leastRegion (lift t (linked g)) (code 1 0) ↔ x ∈ (lift t path).1 := by
  let input := lift t (linked g)
  have seed : code 1 0 ∈ (lift t path).1 := live_code (by decide) (by omega)
  constructor
  · intro found
    have walk := (mem_component.mp found).2
    clear found
    induction walk with
    | refl => exact seed
    | @tail a b _ link ih =>
      have edge : adjacent (induce input (minimum input)) a b = true := adjacent_iff.mpr link
      have scope := OnePortPeel.induced_scope input (minimum input)
      have both := link.elim (scope _) (fun used => (scope _ used).symm)
      exact ring_closed nonempty (by omega) ih both.2 ((induced_adjacent both.1 both.2).symm.trans edge)
  · intro live
    have connected := CrownLift.lift_robust_connected path_scope path_connected path_incident (t := t) [] (by simpa using wide)
    have walk := connected _ (CrownLift.survives_code.mpr ⟨seed,by simp⟩)
      _ (CrownLift.survives_code.mpr ⟨live,by simp⟩)
    refine mem_component.mpr ⟨ring_minimum incident live,?_⟩
    clear live
    induction walk with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail (ring_arc_minimum incident edge)

private theorem alternate {t i : Nat} (wide : 1 < t) : ∃ j < t,j ≠ i := by
  by_cases zero : i = 0
  · exact ⟨1,wide,by omega⟩
  · exact ⟨0,by omega,Ne.symm zero⟩

private theorem ring_boundary {g : Graph} {t x : Nat} {r : List Nat} (wide : 1 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) :
    x ∈ boundary (lift t (linked g)) r ↔ ∃ i < t,x = code 0 i := by
  constructor
  · intro hit
    obtain ⟨live,notIn,y,hy,edge⟩ := mem_boundary.mp hit
    obtain ⟨u,hu,i,hi,rfl⟩ := live_form.mp live
    obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp ((ring _).mp hy)
    have base := ((adjacent_code hi hj).mp edge).1
    rcases path_exits hv hu ((adjacent_symm ..).trans base) with inside | rfl
    · exact (notIn ((ring _).mpr (live_code inside hi))).elim
    · exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj,off⟩ := alternate (i := i) wide
    have witness := (ring (code 1 j)).mpr (live_code (by decide) hj)
    refine mem_boundary.mpr ⟨live_code (center_live g) hi,?_,code 1 j,witness,?_⟩
    · intro wrong
      obtain ⟨v,hv,b,_,eq⟩ := live_form.mp ((ring _).mp wrong)
      rw [← (Nat.pair_eq_pair.mp eq).1] at hv
      exact (by decide : 0 ∉ path.1) hv
    · exact (adjacent_code hi hj).mpr ⟨center_neighbours.mpr ⟨0,first_root g,rfl⟩,off.symm⟩

private theorem ring_stems {g : Graph} {t x : Nat} {r : List Nat} (wide : 1 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) :
    x ∈ stems (lift t (linked g)) r ↔ ∃ v, (v = 1 ∨ v = 3) ∧ ∃ i < t,x = code v i := by
  constructor
  · intro hit
    obtain ⟨inRing,y,atBoundary,edge⟩ := mem_stems.mp hit
    obtain ⟨i,hi,rfl⟩ := (ring_boundary wide ring).mp atBoundary
    obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp ((ring _).mp inRing)
    have e := ((adjacent_code hj hi).mp edge).1
    obtain ⟨w,_,eq⟩ := center_neighbours.mp ((adjacent_symm ..).trans e)
    have choices := path_vertex.mp hv
    unfold stem at eq
    exact ⟨v,by omega,j,hj,rfl⟩
  · rintro ⟨v,dummy,i,hi,rfl⟩
    obtain ⟨j,hj,off⟩ := alternate (i := i) wide
    have hv : v ∈ path.1 := path_vertex.mpr (by tauto)
    have port : code 0 j ∈ boundary (lift t (linked g)) r := (ring_boundary wide ring).mpr ⟨j,hj,rfl⟩
    refine mem_stems.mpr ⟨(ring _).mpr (live_code hv hi),code 0 j,port,?_⟩
    apply (adjacent_code hi hj).mpr
    refine ⟨(adjacent_symm ..).trans ?_,off.symm⟩
    rcases dummy with rfl | rfl
    · exact center_neighbours.mpr ⟨0,first_root g,rfl⟩
    · exact center_neighbours.mpr ⟨1,second_root g,rfl⟩

private theorem ring_interior {g : Graph} {t x : Nat} {r : List Nat} (wide : 1 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) :
    x ∈ interior (lift t (linked g)) r ↔ ∃ v, (v = 2 ∨ v = 4) ∧ ∃ i < t,x = code v i := by
  constructor
  · intro hit
    obtain ⟨inRing,notStem⟩ := mem_interior.mp hit
    obtain ⟨v,hv,i,hi,rfl⟩ := live_form.mp ((ring _).mp inRing)
    have no : ¬(v = 1 ∨ v = 3) := fun h => notStem ((ring_stems wide ring).mpr ⟨v,h,i,hi,rfl⟩)
    exact ⟨v,by have := path_vertex.mp hv; omega,i,hi,rfl⟩
  · rintro ⟨v,dummy,i,hi,rfl⟩
    have hv : v ∈ path.1 := path_vertex.mpr (by tauto)
    refine mem_interior.mpr ⟨(ring _).mpr (live_code hv hi),?_⟩
    intro bad
    obtain ⟨w,hw,j,_,same⟩ := (ring_stems wide ring).mp bad
    have eq := (Nat.pair_eq_pair.mp same).1
    omega

private theorem ring_independent {g : Graph} {t : Nat} {r : List Nat} (wide : 1 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) :
    ∀ x ∈ stems (lift t (linked g)) r,∀ y ∈ stems (lift t (linked g)) r,
      adjacent (lift t (linked g)) x y = false := by
  intro x hx y hy
  obtain ⟨v,hv,i,hi,rfl⟩ := (ring_stems wide ring).mp hx
  obtain ⟨w,hw,j,hj,rfl⟩ := (ring_stems wide ring).mp hy
  apply Bool.eq_false_iff.mpr
  intro bad
  have base := ((adjacent_code hi hj).mp bad).1
  rcases hv with rfl | rfl
  · have candidates := (stem_neighbours (r := 0).mp base).2
    change w = 0 ∨ w = 2 at candidates
    omega
  · have candidates := (stem_neighbours (r := 1).mp base).2
    change w = 0 ∨ w = 4 at candidates
    omega

private theorem ring_interior_bipartite {g : Graph} {t : Nat} {r : List Nat} (wide : 1 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) :
    CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Bipartite
      (induce (lift t (linked g)) (interior (lift t (linked g)) r)).2 := by
  refine ⟨fun x => decide ((Nat.unpair x).1 = 2),?_⟩
  intro e used
  obtain ⟨x,y⟩ := e
  have ends := OnePortPeel.induced_scope (lift t (linked g)) (interior (lift t (linked g)) r) (x,y) used
  have edge := adjacent_iff.mpr (.inl (List.mem_filter.mp used).1)
  obtain ⟨v,hv,i,hi,rfl⟩ := (ring_interior wide ring).mp ends.1
  obtain ⟨w,hw,j,hj,rfl⟩ := (ring_interior wide ring).mp ends.2
  have base := ((adjacent_code hi hj).mp edge).1
  change decide ((Nat.unpair (Nat.pair v i)).1 = 2) ≠ decide ((Nat.unpair (Nat.pair w j)).1 = 2)
  rw [Nat.unpair_pair,Nat.unpair_pair]
  have wLive : w ∈ (linked g).1 := path_in_linked (path_vertex.mpr (by tauto))
  rcases hv with rfl | rfl
  · have possibilities := (first_tip_neighbours wLive).mp base
    change w = 1 ∨ w = 4 at possibilities
    have : w = 4 := by omega
    rw [this]
    exact (by decide : true ≠ false)
  · have possibilities := (second_tip_neighbours wLive).mp base
    change w = 3 ∨ w = 2 at possibilities
    have : w = 2 := by omega
    rw [this]
    exact (by decide : false ≠ true)

private theorem ring_density {g : Graph} {t : Nat} {r : List Nat} (wide : 3 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) :
    ∀ x ∈ boundary (lift t (linked g)) r,
      3 * (misses (lift t (linked g)) (stems (lift t (linked g)) r) x).length < (stems (lift t (linked g)) r).length := by
  have many : 1 < t := by omega
  let input := lift t (linked g)
  let ss := stems input r
  intro x hx
  obtain ⟨i,hi,rfl⟩ := (ring_boundary many ring).mp hx
  let left := layer t 1
  let right := layer t 3
  have layer_form {v w : Nat} : w ∈ layer t v ↔ ∃ j < t,w = code v j := by
    simp only [layer,List.mem_map,List.mem_range,eq_comm]
  have order (v : Nat) : (layer t v).Nodup :=
    List.nodup_range.map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).2)
  have disjoint : List.Disjoint left right := List.disjoint_left.mpr (by
    intro x a b
    obtain ⟨j,_,eq⟩ := layer_form.mp a
    obtain ⟨k,_,same⟩ := layer_form.mp b
    exact (by decide : (1 : Nat) ≠ 3) ((Nat.pair_eq_pair.mp (eq.symm.trans same)).1))
  have joined : (left ++ right).Nodup := List.nodup_append.mpr
    ⟨order _,order _,fun a ha b hb same => List.disjoint_left.mp disjoint ha (same.symm ▸ hb)⟩
  have subset : left ++ right ⊆ ss := by
    intro v used
    rcases List.mem_append.mp used with a | b
    · obtain ⟨j,hj,eq⟩ := layer_form.mp a
      exact (ring_stems many ring).mpr ⟨1,.inl rfl,j,hj,eq⟩
    · obtain ⟨j,hj,eq⟩ := layer_form.mp b
      exact (ring_stems many ring).mpr ⟨3,.inr rfl,j,hj,eq⟩
  have mass : t+t ≤ ss.length := by
    simpa only [left,right,layer,List.length_append,List.length_map,List.length_range] using joined.length_le_of_subset subset
  have missesSubset : misses input ss (code 0 i) ⊆ [code 1 i,code 3 i] := by
    intro v hv
    obtain ⟨uses,no⟩ := mem_misses.mp hv
    obtain ⟨w,hw,j,hj,rfl⟩ := (ring_stems many ring).mp uses
    have atBase : adjacent (linked g) 0 w = true := by
      rcases hw with rfl | rfl
      · exact center_neighbours.mpr ⟨0,first_root g,rfl⟩
      · exact center_neighbours.mpr ⟨1,second_root g,rfl⟩
    have same : i = j := Classical.byContradiction (fun off => by
      have yes := (adjacent_code hi hj).mpr ⟨atBase,off⟩
      rw [no] at yes
      contradiction)
    subst j
    rcases hw with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have fewer : (misses input ss (code 0 i)).length ≤ 2 :=
    ((stems_nodup input r).filter _).length_le_of_subset missesSubset
  change 3 * (misses input ss (code 0 i)).length < ss.length
  omega

private theorem valid_ring {g : Graph} {t : Nat} {r : List Nat} (wide : 3 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) : valid (lift t (linked g)) r = true := by
  have many : 1 < t := by omega
  refine valid_iff.mpr ⟨?_,ring_independent many ring,ring_interior_bipartite many ring,ring_density wide ring⟩
  intro x hx
  obtain ⟨v,hv,i,hi,rfl⟩ := live_form.mp ((ring x).mp hx)
  exact live_code (path_in_linked hv) hi

private theorem filter_after_dedup (keep : Edge → Bool) (edges : List Edge) :
    edges.dedup.filter keep = (edges.filter keep).dedup := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    by_cases fits : keep e = true
    · rw [List.filter_cons,ite_eq_left fits]
      by_cases repeated : e ∈ es
      · rw [List.dedup_cons_of_mem repeated,List.dedup_cons_of_mem (List.mem_filter.mpr ⟨repeated,fits⟩),ih]
      · rw [List.dedup_cons_of_notMem repeated,List.filter_cons,ite_eq_left fits,ih,
          List.dedup_cons_of_notMem (fun found => repeated (List.mem_filter.mp found).1)]
    · rw [List.filter_cons,ite_eq_right fits]
      by_cases repeated : e ∈ es
      · rw [List.dedup_cons_of_mem repeated,ih]
      · rw [List.dedup_cons_of_notMem repeated,List.filter_cons,ite_eq_right fits,ih]

private theorem erase_link {g : Graph} {t : Nat} {r : List Nat} (wide : 1 < t)
    (ring : ∀ x,x ∈ r ↔ x ∈ (lift t path).1) :
    erase (lift t (linked g)) (interior (lift t (linked g)) r) = lift t (frame g) := by
  let internal := interior (lift t (linked g)) r
  let keep := fun e : Edge => !(internal.contains e.1 && internal.contains e.2)
  have fit {e : Edge} : keep e = true ↔ ¬(e.1 ∈ internal ∧ e.2 ∈ internal) := by
    simp only [keep,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,List.contains_iff_mem]
  have extra : (CrownLift.crossing t (tip 0,tip 1)).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e used
    simp only [CrownLift.crossing,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_filter] at used
    obtain ⟨i,hi,j,⟨hj,_⟩,rfl⟩ := used
    have first : (code 2 i) ∈ internal := (ring_interior wide ring).mpr ⟨2,.inl rfl,i,hi,rfl⟩
    have second : (code 4 j) ∈ internal := (ring_interior wide ring).mpr ⟨4,.inr rfl,j,hj,rfl⟩
    exact fun yes => (fit (e := (code 2 i,code 4 j))).mp yes ⟨first,second⟩
  have old : (((frame g).2.flatMap (CrownLift.crossing t)).filter keep) = (frame g).2.flatMap (CrownLift.crossing t) := by
    apply List.filter_eq_self.mpr
    intro e used
    refine fit.mpr ?_
    rintro ⟨left,right⟩
    obtain ⟨v,hv,i,hi,eqLeft⟩ := (ring_interior wide ring).mp left
    obtain ⟨w,hw,j,hj,eqRight⟩ := (ring_interior wide ring).mp right
    have eq : e = (code v i,code w j) := Prod.ext eqLeft eqRight
    subst e
    have lifted : (code v i,code w j) ∈ (lift t (frame g)).2 := List.mem_dedup.mpr used
    have base := ((adjacent_code hi hj).mp (adjacent_iff.mpr (.inl lifted))).1
    have dummy {a : Nat} (h : a = 2 ∨ a = 4) : ∃ s < 2,a = tip s := by
      rcases h with rfl | rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    obtain ⟨a,ha,rfl⟩ := dummy hv
    obtain ⟨b,_,rfl⟩ := dummy hw
    obtain ⟨u,_,same,_,_⟩ := CrownFrame.tips_adjacent.mp base
    omega
  refine Prod.ext rfl ?_
  change (((CrownLift.crossing t (tip 0,tip 1)) ++ (frame g).2.flatMap (CrownLift.crossing t)).dedup.filter keep) = _
  rw [filter_after_dedup,List.filter_append,extra,old,List.nil_append]
  rfl

end CanonicalResidual.ColourApexFold.CrownSideRepair

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Graph Colourable)
open ColourApexFold.CrownLift (code live_code)
open ColourApexFold.CrownSideRepair

private theorem compact_live (f : CNF Nat) : SAT.paletteVertex 0 ∈ (compactAttack f).1 := by
  change SAT.paletteVertex 0 ∈ (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2])
  exact List.mem_flatMap.mpr ⟨(SAT.paletteVertex 0,SAT.paletteVertex 1),List.mem_cons_self,List.mem_cons_self⟩

theorem stopped_graph_repair_candidate (k : Nat) (f : CNF Nat) :
    offer (stoppedGraph k f) (leastRegion (stoppedGraph k f) (code 1 0)) =
      some (ColourApexFold.CrownRecovery.compress (hardGraph k f)) := by
  have shape := fun x => least_region_ring (compact_live f) (compact_source_incident f) (t := k+5) (by omega) (x := x)
  have valid : valid (stoppedGraph k f) (leastRegion (stoppedGraph k f) (code 1 0)) = true :=
    valid_ring (t := k+5) (by omega) shape
  have erases : erase (stoppedGraph k f) (interior (stoppedGraph k f) (leastRegion (stoppedGraph k f) (code 1 0))) =
      hardGraph k f := erase_link (t := k+5) (by omega) shape
  rw [offer,ite_eq_left valid,erases]
  exact hard_graph_shrinks k f

theorem stopped_graph_repair_succeeds (k : Nat) (f : CNF Nat) :
    ∃ out,tryRepair (stoppedGraph k f) = some out ∧
      (Colourable out 3 ↔ f.Satisfiable) ∧ out.1.length < (stoppedGraph k f).1.length := by
  have seed : code 1 0 ∈ ColourApexFold.CrownRecovery.minimum (stoppedGraph k f) :=
    ring_minimum (compact_source_incident f) (live_code (by decide) (by omega : 0 < k+5))
  obtain ⟨out,hit⟩ := try_repair_succeeds seed (stopped_graph_repair_candidate k f)
  exact ⟨out,hit,(try_repair_exact hit).trans (stopped_graph_exact k f),try_repair_progress hit⟩

def recoveredStoppedGraph (k : Nat) (f : CNF Nat) : Graph :=
  let input := stoppedGraph k f
  (tryRepair input).getD input

theorem recovered_stopped_graph_exact (k : Nat) (f : CNF Nat) :
    Colourable (recoveredStoppedGraph k f) 3 ↔ f.Satisfiable := by
  obtain ⟨out,hit,exact_,_⟩ := stopped_graph_repair_succeeds k f
  simpa [recoveredStoppedGraph,hit] using exact_

theorem recovered_stopped_observation_exact (k : Nat) (f : CNF Nat) :
    Colourable (recoveredStoppedGraph k f) 3 ↔ ∃ a,Entry.Exterior.Model (stoppedObservation k f) a :=
  (recovered_stopped_graph_exact k f).trans (stopped_observation_exact k f).symm

theorem recovered_stopped_graph_poly : ComputableInPolyTime
    (fun p : Nat × CNF Nat => recoveredStoppedGraph p.1 p.2) (encPair encUnary encCNF)
    ColourApexFold.CrownAdmission.encGraph := by
  let G := ColourApexFold.CrownAdmission.encGraph
  have recover : ComputableInPolyTime (fun g : Graph => (tryRepair g).getD g) G G :=
    (optionElimWithInput (body := fun (_ : Graph) next => next) try_repair_poly
      (id' (encIn := G)) (snd G G)).of_enc_eq (fun g => by cases tryRepair g <;> rfl)
  exact recover.comp stopped_graph_poly

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour.CrownBarrier
