import ResidualColourCrownLiftNative

namespace CanonicalResidual.ColourApexFold.CrownRecovery

open CrownLift (lift code live_form live_code adjacent_code)
open CrownFrame

set_option maxHeartbeats 450000

def neighbours (g : Graph) (v : Nat) : List Nat := g.1.dedup.filter (adjacent g v)

def degree (g : Graph) (v : Nat) : Nat := (neighbours g v).length

theorem mem_neighbours {g : Graph} {u v : Nat} :
    v ∈ neighbours g u ↔ v ∈ g.1 ∧ adjacent g u v = true := by
  simp only [neighbours,List.mem_filter,List.mem_dedup]

theorem neighbours_unique (g : Graph) (v : Nat) : (neighbours g v).Nodup :=
  (List.nodup_dedup _).filter _

private theorem length_of_same_membership (as bs : List Nat) (da : as.Nodup) (db : bs.Nodup)
    (same : ∀ x,x ∈ as ↔ x ∈ bs) : as.length = bs.length :=
  Nat.le_antisymm (da.length_le_of_subset fun x => (same x).mp)
    (db.length_le_of_subset fun x => (same x).mpr)

private def indices (t i : Nat) := (List.range t).filter (· != i)

private theorem mem_indices {t i j : Nat} : j ∈ indices t i ↔ j < t ∧ j ≠ i := by simp [indices]

private theorem indices_count {t i : Nat} (hi : i < t) : (indices t i).length = t-1 := by
  have base : (List.range t).Nodup := List.nodup_range
  have separate : (i :: indices t i).Nodup := List.nodup_cons.mpr
    ⟨fun h => ((mem_indices.mp h).2 rfl).elim,base.filter _⟩
  have count := length_of_same_membership (i :: indices t i) (List.range t) separate base (by
    intro j
    by_cases eq : j = i
    · subst j
      simp [hi]
    · simp [mem_indices,eq])
  simp only [List.length_cons,List.length_range] at count
  omega

private theorem flat_count (as : List Nat) {t i : Nat} (hi : i < t) :
    (as.flatMap (fun v => (indices t i).map (CrownLift.code v))).length = (t-1) * as.length := by
  induction as with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,indices_count hi,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem lift_degree (g : Graph) {t i : Nat} (hi : i < t) (u : Nat) :
    degree (lift t g) (code u i) = (t-1) * degree g u := by
  let expected := (neighbours g u).flatMap (fun v => (indices t i).map (CrownLift.code v))
  have unique : expected.Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun v _ => (List.nodup_range.filter _).map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).2),
      (neighbours_unique g u).imp ?_⟩
    intro v w apart
    apply List.disjoint_left.mpr
    intro x hv hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hw
    exact apart (Nat.pair_eq_pair.mp eq).1.symm
  have same : ∀ x,x ∈ neighbours (lift t g) (code u i) ↔ x ∈ expected := by
    intro x
    constructor
    · intro h
      obtain ⟨inside,edge⟩ := mem_neighbours.mp h
      obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp inside
      obtain ⟨near,off⟩ := (adjacent_code hi hj).mp edge
      exact List.mem_flatMap.mpr ⟨v,mem_neighbours.mpr ⟨hv,near⟩,
        List.mem_map.mpr ⟨j,mem_indices.mpr ⟨hj,off.symm⟩,rfl⟩⟩
    · intro h
      obtain ⟨v,hv,left⟩ := List.mem_flatMap.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp left
      obtain ⟨live,near⟩ := mem_neighbours.mp hv
      obtain ⟨bound,off⟩ := mem_indices.mp hj
      exact mem_neighbours.mpr ⟨live_code live bound,(adjacent_code hi bound).mpr ⟨near,off.symm⟩⟩
  exact (length_of_same_membership _ _ (neighbours_unique ..) unique same).trans (flat_count _ hi)

private theorem degree_positive {g : Graph} {u : Nat} (present : ∃ v ∈ g.1,adjacent g u v = true) :
    0 < degree g u := by
  obtain ⟨v,hv,edge⟩ := present
  exact List.length_pos_of_mem (mem_neighbours.mpr ⟨hv,edge⟩)

private theorem degree_two {g : Graph} {x u v : Nat}
    (hu : u ∈ neighbours g x) (hv : v ∈ neighbours g x) (different : u ≠ v) : 2 ≤ degree g x := by
  have nd : ([u,v] : List Nat).Nodup := by simp [different]
  exact nd.length_le_of_subset (by simpa using And.intro hu hv)

def LeafRoot (g : Graph) (r : Nat) : Prop :=
  r ∈ roots g ∧ ∀ s ∈ roots g,adjacent (frame g) (tip r) (tip s) = false

theorem dummy_leaf (g : Graph) : LeafRoot g 0 := by
  refine ⟨List.mem_cons_self,fun s _ => Bool.eq_false_iff.mpr ?_⟩
  intro edge
  obtain ⟨u,v,eq,_,_⟩ := tips_adjacent.mp edge
  omega

private theorem tip_degree_one {g : Graph} {r : Nat} (hr : r ∈ roots g) :
    degree (frame g) (tip r) = 1 ↔ LeafRoot g r := by
  have stemAlways : stem r ∈ neighbours (frame g) (tip r) :=
    mem_neighbours.mpr ⟨stem_live hr,(adjacent_symm ..).trans (stem_edge hr)⟩
  constructor
  · intro one
    refine ⟨hr,fun s hs => Bool.eq_false_iff.mpr ?_⟩
    intro edge
    have near : tip s ∈ neighbours (frame g) (tip r) := mem_neighbours.mpr ⟨tip_live hs,edge⟩
    have off : stem r ≠ tip s := by unfold stem tip; omega
    have two := degree_two stemAlways near off
    omega
  · intro leaf
    apply length_of_same_membership (neighbours (frame g) (tip r)) [stem r] (neighbours_unique ..) (by simp)
    intro v
    rw [List.mem_singleton]
    constructor
    · intro h
      obtain ⟨inside,edge⟩ := mem_neighbours.mp h
      rcases vertex_form.mp inside with rfl | ⟨s,hs,rfl | rfl⟩
      · obtain ⟨s,_,eq⟩ := center_adjacent.mp ((adjacent_symm ..).trans edge)
        unfold stem tip at eq
        omega
      · have same := (stem_tip_adjacent.mp ((adjacent_symm ..).trans edge)).1
        rw [same]
      · exact ((leaf.2 s hs).symm.trans edge |> Bool.noConfusion)
    · rintro rfl
      exact stemAlways

theorem frame_minimum_degree {g : Graph} {x : Nat} (hx : x ∈ (frame g).1) :
    degree (frame g) x = 1 ↔ ∃ r,LeafRoot g r ∧ x = tip r := by
  constructor
  · intro one
    rcases vertex_form.mp hx with rfl | ⟨r,hr,rfl | rfl⟩
    · have first : (0 : Nat) ∈ roots g := List.mem_cons_self
      have second : (1 : Nat) ∈ roots g := List.mem_cons_of_mem _ List.mem_cons_self
      have a : stem 0 ∈ neighbours (frame g) 0 := mem_neighbours.mpr ⟨stem_live first,center_edge first⟩
      have b : stem 1 ∈ neighbours (frame g) 0 := mem_neighbours.mpr ⟨stem_live second,center_edge second⟩
      have two := degree_two a b (by decide)
      omega
    · have a : 0 ∈ neighbours (frame g) (stem r) := mem_neighbours.mpr
        ⟨center_live g,(adjacent_symm ..).trans (center_edge hr)⟩
      have b : tip r ∈ neighbours (frame g) (stem r) := mem_neighbours.mpr ⟨tip_live hr,stem_edge hr⟩
      have two := degree_two a b (by unfold tip; omega)
      omega
    · exact ⟨r,(tip_degree_one hr).mp one,rfl⟩
  · rintro ⟨r,good,rfl⟩
    exact (tip_degree_one good.1).mpr good

def degreeTable (g : Graph) : List (Nat × Nat) := g.1.dedup.map fun v => (v,degree g v)

def isMinimum (table : List (Nat × Nat)) (r : Nat × Nat) : Bool :=
  table.all fun other => decide (r.2 ≤ other.2)

def minimum (g : Graph) : List Nat :=
  let table := degreeTable g
  (table.filter (isMinimum table)).map Prod.fst

theorem mem_minimum {g : Graph} {v : Nat} : v ∈ minimum g ↔
    v ∈ g.1 ∧ ∀ x ∈ g.1,degree g v ≤ degree g x := by
  simp only [minimum,List.mem_map,List.mem_filter,degreeTable,List.mem_dedup,isMinimum,
    List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨row,⟨⟨u,hu,rfl⟩,small⟩,rfl⟩
    exact ⟨hu,fun x hx => small (x,degree g x) ⟨x,hx,rfl⟩⟩
  · rintro ⟨hv,small⟩
    refine ⟨(v,degree g v),⟨⟨v,hv,rfl⟩,?_⟩,rfl⟩
    intro row hrow
    obtain ⟨x,hx,eq⟩ := hrow
    rw [← eq]
    exact small x hx

theorem lift_frame_minimum {g : Graph} {t : Nat} (wide : 1 < t) {x : Nat} :
    x ∈ minimum (lift t (frame g)) ↔ ∃ r,LeafRoot g r ∧ ∃ i < t,x = code (tip r) i := by
  constructor
  · intro h
    obtain ⟨used,minimal⟩ := mem_minimum.mp h
    obtain ⟨v,hv,i,hi,rfl⟩ := live_form.mp used
    have seed := (dummy_leaf g).1
    have le := minimal _ (live_code (tip_live seed) (show 0 < t by omega))
    rw [lift_degree _ hi,lift_degree _ (show 0 < t by omega),(tip_degree_one seed).mpr (dummy_leaf g)] at le
    have positive := degree_positive (frame_without_isolates _ v hv)
    have factor : 0 < t-1 := by omega
    have d := Nat.le_of_mul_le_mul_left le factor
    obtain ⟨r,leaf,rfl⟩ := (frame_minimum_degree hv).mp (by omega)
    exact ⟨r,leaf,i,hi,rfl⟩
  · rintro ⟨r,leaf,i,hi,rfl⟩
    refine mem_minimum.mpr ⟨live_code (tip_live leaf.1) hi,fun y hy => ?_⟩
    obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp hy
    rw [lift_degree _ hi,lift_degree _ hj,(tip_degree_one leaf.1).mpr leaf]
    exact Nat.mul_le_mul_left _ (degree_positive (frame_without_isolates _ v hv))

end CanonicalResidual.ColourApexFold.CrownRecovery
