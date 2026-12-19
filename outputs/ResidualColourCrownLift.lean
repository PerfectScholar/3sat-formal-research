import ResidualWideRelativeColourTwinCoreRank

namespace CanonicalResidual.ColourApexFold.CrownLift

open WideRelativeCompletion.PairCompatibility.ObservedColour (VertexWalk VertexConnected)
open Relation

set_option maxHeartbeats 500000

abbrev code := Nat.pair

def layer (t v : Nat) : List Nat := (List.range t).map (code v)

def crossing (t : Nat) (e : Edge) : List Edge :=
  (List.range t).flatMap fun i =>
    ((List.range t).filter (· != i)).map fun j => (code e.1 i,code e.2 j)

/-- Replace each base edge by all cross-layer edges except the matching of equal indices. -/
def lift (t : Nat) (g : Graph) : Graph :=
  ((g.1.flatMap (layer t)).dedup,(g.2.flatMap (crossing t)).dedup)

def DistinctNeighbourhoods (g : Graph) : Prop :=
  ∀ u ∈ g.1,∀ v ∈ g.1,(∀ w ∈ g.1, adjacent g u w = adjacent g v w) → u = v

def WithoutIsolates (g : Graph) : Prop :=
  ∀ u ∈ g.1,∃ v ∈ g.1,adjacent g u v = true

def afterDeletion (g : Graph) (held : List Nat) : Graph :=
  induce g (g.1.filter fun v => !held.contains v)

theorem live_form {t : Nat} {g : Graph} {x : Nat} :
    x ∈ (lift t g).1 ↔ ∃ v ∈ g.1,∃ i < t,x = code v i := by
  simp only [lift,List.mem_dedup,List.mem_flatMap,layer,List.mem_map,List.mem_range,eq_comm]

theorem live_code {t : Nat} {g : Graph} {v i : Nat} (hv : v ∈ g.1) (hi : i < t) :
    code v i ∈ (lift t g).1 := live_form.mpr ⟨v,hv,i,hi,rfl⟩

private theorem crossing_form {t : Nat} {g : Graph} {e : Edge} :
    e ∈ (lift t g).2 ↔ ∃ uv ∈ g.2,∃ i < t,∃ j < t,i ≠ j ∧ e = (code uv.1 i,code uv.2 j) := by
  simp only [lift,List.mem_dedup,List.mem_flatMap,crossing,List.mem_range,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨uv,hu,i,hi,j,⟨hj,off⟩,rfl⟩
    exact ⟨uv,hu,i,hi,j,hj,Ne.symm off,rfl⟩
  · rintro ⟨uv,hu,i,hi,j,hj,off,rfl⟩
    exact ⟨uv,hu,i,hi,j,⟨hj,Ne.symm off⟩,rfl⟩

theorem edge_code {t : Nat} {g : Graph} {u v i j : Nat} :
    (code u i,code v j) ∈ (lift t g).2 ↔ (u,v) ∈ g.2 ∧ i < t ∧ j < t ∧ i ≠ j := by
  constructor
  · intro h
    obtain ⟨e,he,a,ha,b,hb,off,eq⟩ := crossing_form.mp h
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp left
    obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp right
    exact ⟨he,ha,hb,off⟩
  · rintro ⟨he,hi,hj,off⟩
    exact crossing_form.mpr ⟨(u,v),he,i,hi,j,hj,off,rfl⟩

theorem adjacent_code {t : Nat} {g : Graph} {u v i j : Nat} (hi : i < t) (hj : j < t) :
    adjacent (lift t g) (code u i) (code v j) = true ↔ adjacent g u v = true ∧ i ≠ j := by
  simp only [adjacent_iff,edge_code,hi,hj,true_and]
  constructor
  · rintro (⟨edge,off⟩ | ⟨edge,off⟩)
    · exact ⟨Or.inl edge,off⟩
    · exact ⟨Or.inr edge,Ne.symm off⟩
  · rintro ⟨edge,off⟩
    exact edge.imp (fun h => ⟨h,off⟩) (fun h => ⟨h,Ne.symm off⟩)

theorem lift_scoped {g : Graph} (hScope : PairQuotient.ScopedEdges g) (t : Nat) :
    PairQuotient.ScopedEdges (lift t g) := by
  intro e he
  obtain ⟨uv,used,i,hi,j,hj,_,rfl⟩ := crossing_form.mp he
  exact ⟨live_code (hScope uv used).1 hi,live_code (hScope uv used).2 hj⟩

theorem lift_loopless (g : Graph) (t : Nat) : ∀ e ∈ (lift t g).2,e.1 ≠ e.2 := by
  intro e he same
  obtain ⟨uv,_,i,_,j,_,different,rfl⟩ := crossing_form.mp he
  exact different (Nat.pair_eq_pair.mp same).2

theorem lift_exact (g : Graph) {t : Nat} (many : 4 ≤ t) :
    Colourable (lift t g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨a,proper⟩
    have duplicate (v : Nat) : ∃ i < t,∃ j < t,i ≠ j ∧ a (code v i) = a (code v j) := by
      let four (i : Fin 4) := a (code v i.val)
      by_contra missing
      have inj : Function.Injective four := by
        intro i j same
        apply Fin.ext
        by_contra off
        exact missing ⟨i.val,i.isLt.trans_le many,j.val,j.isLt.trans_le many,off,same⟩
      have count := Fintype.card_le_of_injective four inj
      simp at count
    classical
    let paint (v : Nat) := a (code v (duplicate v).choose)
    refine ⟨paint,fun u hu v hv edge same => ?_⟩
    let i := (duplicate u).choose
    let j := (duplicate v).choose
    obtain ⟨hi,k,hk,off,equal⟩ := (duplicate u).choose_spec
    have hj := (duplicate v).choose_spec.1
    change a (code u i) = a (code v j) at same
    by_cases distinct : i = j
    · have other : k ≠ j := fun h => off (distinct.trans h.symm)
      have link := (adjacent_code hk hj).mpr ⟨edge,other⟩
      exact proper _ (live_code hu hk) _ (live_code hv hj) link (equal.symm.trans same)
    · have link := (adjacent_code hi hj).mpr ⟨edge,distinct⟩
      exact proper _ (live_code hu hi) _ (live_code hv hj) link same
  · rintro ⟨a,proper⟩
    let paint (x : Nat) := a x.unpair.1
    refine ⟨paint,fun x hx y hy edge => ?_⟩
    obtain ⟨u,hu,i,hi,rfl⟩ := live_form.mp hx
    obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp hy
    simpa [paint] using proper u hu v hv ((adjacent_code hi hj).mp edge).1

private theorem fresh_index {t : Nat} (held : List Nat) (few : held.length + 2 < t) (v i j : Nat) :
    ∃ k < t, code v k ∉ held ∧ k ≠ i ∧ k ≠ j := by
  by_contra no
  let candidates := layer t v
  have unique : candidates.Nodup :=
    (List.nodup_range).map (fun _ _ eq => (Nat.pair_eq_pair.mp eq).2)
  have contained : candidates ⊆ code v i :: code v j :: held := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    by_contra miss
    simp only [List.mem_cons,not_or,Nat.pair_eq_pair,true_and] at miss
    exact no ⟨k,List.mem_range.mp hk,miss.2.2,miss.1,miss.2.1⟩
  have count := unique.length_le_of_subset contained
  simp only [candidates,layer,List.length_map,List.length_range,List.length_cons] at count
  omega

theorem survives_code {g : Graph} {held : List Nat} {x : Nat} :
    x ∈ (afterDeletion g held).1 ↔ x ∈ g.1 ∧ x ∉ held := by
  simp [afterDeletion,induce,List.mem_filter]

theorem lift_fresh_vertex {g : Graph} {u : Nat} (live : u ∈ g.1) {t : Nat}
    (held : List Nat) (few : held.length + 2 < t) :
    ∃ v ∈ (lift t g).1,v ∉ held := by
  obtain ⟨i,hi,off,_,_⟩ := fresh_index held few u 0 0
  exact ⟨code u i,live_code live hi,off⟩

theorem lift_neighbour_avoiding {g : Graph} (incident : WithoutIsolates g) {t : Nat}
    (held : List Nat) (few : held.length + 2 < t) {u : Nat} (live : u ∈ (lift t g).1) :
    ∃ v ∈ (lift t g).1,v ∉ held ∧ adjacent (lift t g) u v = true := by
  obtain ⟨x,hx,i,hi,rfl⟩ := live_form.mp live
  obtain ⟨y,hy,edge⟩ := incident x hx
  obtain ⟨j,hj,off,distinct,_⟩ := fresh_index held few y i 0
  exact ⟨code y j,live_code hy hj,off,(adjacent_code hi hj).mpr ⟨edge,distinct.symm⟩⟩

theorem lift_robust_connected {g : Graph} (hScope : PairQuotient.ScopedEdges g)
    (connected : VertexConnected g) (incident : WithoutIsolates g)
    {t : Nat} (held : List Nat) (few : held.length + 2 < t) :
    VertexConnected (afterDeletion (lift t g) held) := by
  let out := afterDeletion (lift t g) held
  have live {v i : Nat} (hv : v ∈ g.1) (hi : i < t) (off : code v i ∉ held) :
      code v i ∈ out.1 := survives_code.mpr ⟨live_code hv hi,off⟩
  have link {u v i j : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) (hi : i < t) (hj : j < t)
      (ui : code u i ∉ held) (vj : code v j ∉ held) (edge : adjacent g u v = true) (off : i ≠ j) :
      adjacent out (code u i) (code v j) = true :=
    (induced_adjacent (live hu hi ui) (live hv hj vj)).trans ((adjacent_code hi hj).mpr ⟨edge,off⟩)
  have within {v i j : Nat} (hv : v ∈ g.1) (hi : i < t) (hj : j < t)
      (vi : code v i ∉ held) (vj : code v j ∉ held) : VertexWalk out (code v i) (code v j) := by
    obtain ⟨w,hw,edge⟩ := incident v hv
    obtain ⟨k,hk,wk,first,second⟩ := fresh_index held few w i j
    have path : VertexWalk out (code v i) (code w k) := .single (link hv hw hi hk vi wk edge first.symm)
    exact path.tail
      (link hw hv hk hj wk vj ((adjacent_symm g w v).trans edge) second)
  classical
  let tag (v : Nat) := (fresh_index held few v 0 0).choose
  have tagBound (v : Nat) : tag v < t := (fresh_index held few v 0 0).choose_spec.1
  have tagLive (v : Nat) : code v (tag v) ∉ held := (fresh_index held few v 0 0).choose_spec.2.1
  have crosses {u v : Nat} (edge : adjacent g u v = true) : VertexWalk out (code u (tag u)) (code v (tag v)) := by
    have inEnds : u ∈ g.1 ∧ v ∈ g.1 := by
      rcases adjacent_iff.mp edge with fwd | back
      · exact hScope _ fwd
      · exact (hScope _ back).symm
    obtain ⟨k,hk,vk,off,_⟩ := fresh_index held few v (tag u) 0
    have path : VertexWalk out (code u (tag u)) (code v k) :=
      .single (link inEnds.1 inEnds.2 (tagBound u) hk (tagLive u) vk edge off.symm)
    exact path.trans
      (within inEnds.2 hk (tagBound v) vk (tagLive v))
  have liftWalk {u v : Nat} (walk : VertexWalk g u v) : VertexWalk out (code u (tag u)) (code v (tag v)) := by
    induction walk with
    | refl => exact .refl
    | tail _ edge ih => exact ih.trans (crosses edge)
  intro a ha b hb
  obtain ⟨aInside,aOff⟩ := survives_code.mp ha
  obtain ⟨bInside,bOff⟩ := survives_code.mp hb
  obtain ⟨u,hu,i,hi,rfl⟩ := live_form.mp aInside
  obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp bInside
  exact (within hu hi (tagBound u) aOff (tagLive u)).trans
    ((liftWalk (connected u hu v hv)).trans (within hv (tagBound v) hj (tagLive v) bOff))

theorem lift_distinct_neighbourhoods {g : Graph} (distinct : DistinctNeighbourhoods g)
    (incident : WithoutIsolates g) {t : Nat} (many : 2 < t) : DistinctNeighbourhoods (lift t g) := by
  intro x hx y hy same
  obtain ⟨u,hu,i,hi,rfl⟩ := live_form.mp hx
  obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp hy
  have base : u = v := distinct u hu v hv (by
    intro w hw
    obtain ⟨k,hk,_,ik,jk⟩ := fresh_index [] (by simpa using many) w i j
    have equal := same _ (live_code hw hk)
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun edge => ((adjacent_code hj hk).mp (equal ▸ (adjacent_code hi hk).mpr ⟨edge,ik.symm⟩)).1,
      fun edge => ((adjacent_code hi hk).mp (equal.symm ▸ (adjacent_code hj hk).mpr ⟨edge,jk.symm⟩)).1⟩)
  subst v
  by_contra off
  obtain ⟨w,hw,edge⟩ := incident u hu
  have unequal : j ≠ i := fun eq => off (congrArg (code u) eq.symm)
  have linked := (adjacent_code hj hi).mpr ⟨edge,unequal⟩
  have impossible := (same _ (live_code hw hi)).trans linked
  exact ((adjacent_code hi hi).mp impossible).2 rfl

end CanonicalResidual.ColourApexFold.CrownLift
