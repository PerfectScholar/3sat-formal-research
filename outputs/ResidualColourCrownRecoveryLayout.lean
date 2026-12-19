import ResidualColourCrownRecoveryDegree

namespace CanonicalResidual.ColourApexFold.CrownRecovery

open CrownLift (lift code live_form live_code adjacent_code)
open CrownFrame

set_option maxHeartbeats 450000

def expand (g : Graph) (seeds : List Nat) : List Nat :=
  g.1.dedup.filter fun v => seeds.any (fun u => adjacent g u v)

def findHub (g : Graph) (leaves : List Nat) : List Nat :=
  (expand g (expand g leaves)).filter fun v => !leaves.contains v

def remaining (g : Graph) (leaves hub stems : List Nat) : List Nat :=
  g.1.dedup.filter fun v => !leaves.contains v && !hub.contains v && !stems.contains v

/-- Names of the retained tips and of the stems that identify their copies. -/
def layout (g : Graph) : List Nat × List Nat :=
  let leaves := minimum g
  let hub := findHub g leaves
  let stems := expand g hub
  (remaining g leaves hub stems,stems)

theorem mem_expand {g : Graph} {seeds : List Nat} {v : Nat} :
    v ∈ expand g seeds ↔ v ∈ g.1 ∧ ∃ u ∈ seeds,adjacent g u v = true := by
  simp only [expand,List.mem_filter,List.mem_dedup,List.any_eq_true]

private theorem two_spare {t : Nat} (wide : 2 < t) (i j : Nat) :
    ∃ k < t,k ≠ i ∧ k ≠ j := by
  by_contra no
  have only : List.range t ⊆ [i,j] := by
    intro k hk
    by_contra off
    have apart : k ≠ i ∧ k ≠ j := by simpa using off
    exact no ⟨k,List.mem_range.mp hk,apart⟩
  have count := List.nodup_range.length_le_of_subset only
  simp only [List.length_range,List.length_cons,List.length_nil] at count
  omega

private theorem leaf_link {g : Graph} {r v : Nat} (leaf : LeafRoot g r) (hv : v ∈ (frame g).1)
    (edge : adjacent (frame g) (tip r) v = true) : v = stem r := by
  rcases vertex_form.mp hv with rfl | ⟨s,hs,rfl | rfl⟩
  · obtain ⟨w,_,eq⟩ := center_adjacent.mp ((adjacent_symm ..).trans edge)
    unfold tip stem at eq
    omega
  · have same := (stem_tip_adjacent.mp ((adjacent_symm ..).trans edge)).1
    rw [same]
  · exact ((leaf.2 s hs).symm.trans edge |> Bool.noConfusion)

theorem leaf_shell {g : Graph} {t : Nat} (wide : 2 < t) {x : Nat} :
    x ∈ expand (lift t (frame g)) (minimum (lift t (frame g))) ↔
      ∃ r,LeafRoot g r ∧ ∃ i < t,x = code (stem r) i := by
  constructor
  · intro h
    obtain ⟨inside,seeds,used,edge⟩ := mem_expand.mp h
    obtain ⟨r,leaf,i,hi,rfl⟩ := (lift_frame_minimum (by omega)).mp used
    obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp inside
    exact ⟨r,leaf,j,hj,congrArg (fun v => code v j) (leaf_link leaf hv ((adjacent_code hi hj).mp edge).1)⟩
  · rintro ⟨r,leaf,j,hj,rfl⟩
    obtain ⟨i,hi,off,_⟩ := two_spare wide j j
    exact mem_expand.mpr ⟨live_code (stem_live leaf.1) hj,code (tip r) i,
      (lift_frame_minimum (by omega)).mpr ⟨r,leaf,i,hi,rfl⟩,
      (adjacent_code hi hj).mpr ⟨(adjacent_symm ..).trans (stem_edge leaf.1),off⟩⟩

theorem hub_form {g : Graph} {t : Nat} (wide : 2 < t) {x : Nat} :
    x ∈ findHub (lift t (frame g)) (minimum (lift t (frame g))) ↔ ∃ i < t,x = code 0 i := by
  constructor
  · intro h
    have h' := List.mem_filter.mp h
    obtain ⟨inside,seeds,used,edge⟩ := mem_expand.mp h'.1
    obtain ⟨r,leaf,i,hi,rfl⟩ := (leaf_shell wide).mp used
    obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp inside
    rcases (stem_adjacent.mp ((adjacent_code hi hj).mp edge).1).2 with rfl | rfl
    · exact ⟨j,hj,rfl⟩
    · have inside := (lift_frame_minimum (by omega)).mpr ⟨r,leaf,j,hj,rfl⟩
      have off : code (tip r) j ∉ minimum (lift t (frame g)) := by simpa using h'.2
      exact (off inside).elim
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,off,_⟩ := two_spare wide j j
    have leaf := dummy_leaf g
    have back := (adjacent_symm ..).trans (center_edge leaf.1)
    have reaches : code 0 j ∈ expand (lift t (frame g)) (expand (lift t (frame g)) (minimum (lift t (frame g)))) :=
      mem_expand.mpr ⟨live_code (center_live g) hj,code (stem 0) i,
        (leaf_shell wide).mpr ⟨0,leaf,i,hi,rfl⟩,(adjacent_code hi hj).mpr ⟨back,off⟩⟩
    have offMin : code 0 j ∉ minimum (lift t (frame g)) := by
      intro seen
      obtain ⟨r,_,k,_,same⟩ := (lift_frame_minimum (by omega)).mp seen
      have eq := (Nat.pair_eq_pair.mp same).1
      unfold tip at eq
      omega
    exact List.mem_filter.mpr ⟨reaches,by simpa using offMin⟩

theorem stems_form {g : Graph} {t : Nat} (wide : 2 < t) {x : Nat} :
    x ∈ (layout (lift t (frame g))).2 ↔ ∃ r ∈ roots g,∃ i < t,x = code (stem r) i := by
  change x ∈ expand (lift t (frame g)) (findHub (lift t (frame g)) (minimum (lift t (frame g)))) ↔ _
  constructor
  · intro h
    obtain ⟨live,seeds,used,edge⟩ := mem_expand.mp h
    obtain ⟨i,hi,rfl⟩ := (hub_form wide).mp used
    obtain ⟨v,hv,j,hj,rfl⟩ := live_form.mp live
    obtain ⟨r,hr,rfl⟩ := center_adjacent.mp ((adjacent_code hi hj).mp edge).1
    exact ⟨r,hr,j,hj,rfl⟩
  · rintro ⟨r,hr,j,hj,rfl⟩
    obtain ⟨i,hi,off,_⟩ := two_spare wide j j
    exact mem_expand.mpr ⟨live_code (stem_live hr) hj,code 0 i,(hub_form wide).mpr ⟨i,hi,rfl⟩,
      (adjacent_code hi hj).mpr ⟨center_edge hr,off⟩⟩

def active (g : Graph) (u : Nat) : Prop := u ∈ g.1 ∧ ∃ v ∈ g.1,adjacent g u v = true

private theorem root_from_active {g : Graph} {r : Nat} (hr : r ∈ roots g) (notLeaf : ¬ LeafRoot g r) :
    ∃ u, active g u ∧ r = u+2 := by
  have withEdge : ∃ s ∈ roots g,adjacent (frame g) (tip r) (tip s) = true := by
    by_contra absence
    exact notLeaf ⟨hr,fun s hs => Bool.eq_false_iff.mpr (fun edge => absence ⟨s,hs,edge⟩)⟩
  obtain ⟨s,hs,edge⟩ := withEdge
  obtain ⟨u,v,rfl,rfl,near⟩ := tips_adjacent.mp edge
  have oldLive {a : Nat} (h : a+2 ∈ roots g) : a ∈ g.1 := by
    rcases List.mem_cons.mp h with eq | h
    · omega
    rcases List.mem_cons.mp h with eq | h
    · omega
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
    exact (show b = a by omega) ▸ hb
  exact ⟨u,⟨oldLive hr,v,oldLive hs,near⟩,rfl⟩

theorem active_not_leaf {g : Graph} {u : Nat} (used : active g u) : ¬ LeafRoot g (u+2) := by
  intro leaf
  obtain ⟨v,hv,edge⟩ := used.2
  have link := tips_adjacent.mpr ⟨u,v,rfl,rfl,edge⟩
  exact Bool.noConfusion ((leaf.2 (v+2) (root_in hv)).symm.trans link)

theorem tips_form {g : Graph} {t : Nat} (wide : 2 < t) {x : Nat} :
    x ∈ (layout (lift t (frame g))).1 ↔ ∃ u,active g u ∧ ∃ i < t,x = code (tip (u+2)) i := by
  let h := lift t (frame g)
  let leaves := minimum h
  let hub := findHub h leaves
  let stems := (layout h).2
  have mem : x ∈ (layout h).1 ↔ x ∈ h.1 ∧ x ∉ leaves ∧ x ∉ hub ∧ x ∉ stems := by
    change x ∈ remaining h leaves hub stems ↔ _
    simp [remaining,and_assoc]
  rw [mem]
  constructor
  · rintro ⟨present,noLeaf,noHub,noStem⟩
    obtain ⟨v,hv,i,hi,rfl⟩ := live_form.mp present
    rcases vertex_form.mp hv with rfl | ⟨r,hr,rfl | rfl⟩
    · exact (noHub ((hub_form wide).mpr ⟨i,hi,rfl⟩)).elim
    · exact (noStem ((stems_form wide).mpr ⟨r,hr,i,hi,rfl⟩)).elim
    · have notLeaf : ¬ LeafRoot g r :=
        fun leaf => noLeaf ((lift_frame_minimum (by omega)).mpr ⟨r,leaf,i,hi,rfl⟩)
      obtain ⟨u,hu,rfl⟩ := root_from_active hr notLeaf
      exact ⟨u,hu,i,hi,rfl⟩
  · rintro ⟨u,hu,i,hi,rfl⟩
    refine ⟨live_code (tip_live (root_in hu.1)) hi,?_,?_,?_⟩
    · intro leaf
      obtain ⟨r,hr,j,_,eq⟩ := (lift_frame_minimum (by omega)).mp leaf
      have same := (Nat.pair_eq_pair.mp eq).1
      unfold tip at same
      have sameRoot : r = u+2 := by omega
      exact active_not_leaf hu (sameRoot ▸ hr)
    · intro used
      obtain ⟨j,_,eq⟩ := (hub_form wide).mp used
      have same := (Nat.pair_eq_pair.mp eq).1
      unfold tip at same
      omega
    · intro used
      obtain ⟨r,_,j,_,eq⟩ := (stems_form wide).mp used
      have same := (Nat.pair_eq_pair.mp eq).1
      unfold tip stem at same
      omega

def shareStem (g : Graph) (stems : List Nat) (x y : Nat) : Bool :=
  stems.any fun s => adjacent g x s && adjacent g y s

theorem share_stem_exact {g : Graph} {t : Nat} (wide : 2 < t) {u v i j : Nat}
    (hu : active g u) (hi : i < t) (hj : j < t) :
    shareStem (lift t (frame g)) (layout (lift t (frame g))).2
      (code (tip (u+2)) i) (code (tip (v+2)) j) = true ↔ u = v := by
  simp only [shareStem,List.any_eq_true,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨name,seen,left,right⟩
    obtain ⟨r,hr,k,hk,rfl⟩ := (stems_form wide).mp seen
    have l := (stem_tip_adjacent.mp ((adjacent_symm ..).trans ((adjacent_code hi hk).mp left).1)).1
    have r := (stem_tip_adjacent.mp ((adjacent_symm ..).trans ((adjacent_code hj hk).mp right).1)).1
    omega
  · rintro rfl
    obtain ⟨k,hk,left,right⟩ := two_spare wide i j
    have live := root_in hu.1
    have edge := (adjacent_symm ..).trans (stem_edge live)
    exact ⟨code (stem (u+2)) k,(stems_form wide).mpr ⟨u+2,live,k,hk,rfl⟩,
      (adjacent_code hi hk).mpr ⟨edge,left.symm⟩,(adjacent_code hj hk).mpr ⟨edge,right.symm⟩⟩

end CanonicalResidual.ColourApexFold.CrownRecovery
