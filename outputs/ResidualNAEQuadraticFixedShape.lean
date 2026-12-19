import ResidualNAEQuadraticFixedPadding

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Fixed

open Iteration (live_hit live_nodup fuel)

set_option maxHeartbeats 1900000

private def rootKey (k : Key) : Key := (root k.1,root k.2)

private theorem root_injective : Function.Injective root := by
  intro x y h
  change 8*x+6 = 8*y+6 at h
  omega

private theorem fans_keys (xs : List Nat) (unique : xs.Nodup) :
    ((fans xs).map Prod.fst).Nodup := by
  rw [fans,List.map_flatMap,List.nodup_flatMap]
  refine ⟨?_,unique.imp ?_⟩
  · intro x hx
    simp only [fan,List.map_map]
    apply (show slots.Nodup by decide).map
    intro j k eq
    have fst := congrArg Prod.fst eq
    change 8*x+j = 8*x+k at fst
    omega
  · intro x y ne
    apply List.disjoint_left.mpr
    intro p px py
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp px
    obtain ⟨s,hs,eq⟩ := List.mem_map.mp py
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
    exact ne (root_injective (congrArg Prod.snd eq).symm)

private theorem renamed_key (r : Coupling) :
    (rename r).1.1 % 8 = 6 ∧ (rename r).1.2 % 8 = 6 := by
  unfold rename root
  dsimp
  omega

private theorem fan_key {r : Coupling} {xs : List Nat} (hr : r ∈ fans xs) :
    1 ≤ r.1.1 % 8 ∧ r.1.1 % 8 ≤ 5 ∧ r.1.2 % 8 = 6 ∧ r.1.1 < r.1.2 ∧ r.2 = -1 := by
  obtain ⟨x,_,j,hj,rfl⟩ := mem_fans.mp hr
  obtain ⟨lo,hi⟩ := slot_range hj
  change 1 ≤ (8*x+j)%8 ∧ (8*x+j)%8 ≤ 5 ∧ (8*x+6)%8 = 6 ∧ 8*x+j < 8*x+6 ∧ (-1 : Int) = -1
  exact ⟨by omega,by omega,by omega,by omega,rfl⟩

private theorem reserve_member {r : Coupling} {k : Int} (h : r ∈ reserves k) :
    r.1 ∈ reserveKeys ∧ r.2 = k := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact ⟨hp,rfl⟩

theorem pad_canonical (e : Energy) : Canonical (pad e).2 := by
  let c := Budget.normalize e
  let xs := liveNames c.2
  let k : Int := strength c
  obtain ⟨keys,weights⟩ := normalize_canonical e
  change Canonical (c.2.map rename ++ fans xs ++ reserves k)
  have nz : k ≠ 0 := by change (↑(1+c.1.natAbs+Budget.edgeMass c.2) : Int) ≠ 0; omega
  refine ⟨?_,?_⟩
  · rw [List.map_append,List.map_append,List.nodup_append,List.nodup_append]
    have inject : Function.Injective rootKey := by
      intro p q eq
      exact Prod.ext (root_injective (congrArg Prod.fst eq)) (root_injective (congrArg Prod.snd eq))
    have base : ((c.2.map rename).map Prod.fst).Nodup := by
      simpa only [List.map_map,Function.comp_def,rename,rootKey] using keys.map inject
    have reservoir : ((reserves k).map Prod.fst).Nodup := by
      simpa [reserves,List.map_map,Function.comp_def] using (show reserveKeys.Nodup by decide)
    have near : ∀ p ∈ (c.2.map rename).map Prod.fst, ∀ q ∈ (fans xs).map Prod.fst, p ≠ q := by
      intro p hp q hq same
      subst q
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp hq
      have m := (renamed_key s).1
      have v := (fan_key ht).2.1
      change t.1 = (rename s).1 at eq
      rw [eq,m] at v
      omega
    refine ⟨⟨base,fans_keys xs (live_nodup _),near⟩,reservoir,?_⟩
    intro p hp q hq same
    subst q
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have zero := (reserved_key _ (reserve_member hr).1).2.2
    rcases List.mem_append.mp hp with first | second
    · obtain ⟨t,ht,eq⟩ := List.mem_map.mp first
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
      have high := (renamed_key z).2
      change (rename z).1 = r.1 at eq
      rw [eq,zero] at high
      omega
    · obtain ⟨t,ht,eq⟩ := List.mem_map.mp second
      have high := (fan_key ht).2.2.1
      change t.1 = r.1 at eq
      rw [eq,zero] at high
      omega
  · intro r hr
    rcases List.mem_append.mp hr with prior | reservoir
    · rcases List.mem_append.mp prior with wires | leaves
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp wires
        have sh := weights x hx
        change 8*x.1.1+6 < 8*x.1.2+6 ∧ x.2 ≠ 0
        exact ⟨by omega,sh.2⟩
      · obtain ⟨_,_,_,before,weight⟩ := fan_key leaves
        exact ⟨before,by rw [weight]; decide⟩
    · obtain ⟨key,weight⟩ := reserve_member reservoir
      exact ⟨(reserved_key _ key).1,weight ▸ nz⟩

private theorem touch_iff (v : Nat) (r : Coupling) :
    touches v r = true ↔ r.1.1 ≠ r.1.2 ∧ (r.1.1 = v ∨ r.1.2 = v) := by
  simp [touches]

private theorem fan_sublist {x : Nat} {xs : List Nat} (h : x ∈ xs) : List.Sublist (fan x) (fans xs) := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    change List.Sublist (fan x) (fan y ++ fans ys)
    rcases List.mem_cons.mp h with rfl | rest
    · exact List.sublist_append_left ..
    · exact (ih rest).trans (List.sublist_append_right ..)

private theorem root_degree {x : Nat} {xs : List Nat} (h : x ∈ xs) (a b : List Coupling) :
    5 ≤ ((a ++ fans xs ++ b).filter (touches (root x))).length := by
  have fanSize : ((fan x).filter (touches (root x))).length = 5 := by
    have keep : (fan x).filter (touches (root x)) = fan x := by
      apply List.filter_eq_self.mpr
      intro r hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      have hi := (slot_range hj).2
      exact (touch_iff _ _).mpr ⟨by change 8*x+j ≠ 8*x+6; omega,Or.inr rfl⟩
    rw [keep]
    rfl
  rw [← fanSize,List.filter_append,List.filter_append,List.length_append,List.length_append]
  have len := ((fan_sublist h).filter (touches (root x))).length_le
  omega

private theorem reserved_degree (v : Nat) (k : Int) :
    ((reserves k).filter (touches v)).length ≤ 2 := by
  by_cases h0 : v = 0
  · simp [reserves,reserveKeys,touches,h0]
  by_cases h8 : v = 8
  · simp [reserves,reserveKeys,touches,h8]
  by_cases h16 : v = 16
  · simp [reserves,reserveKeys,touches,h16]
  by_cases h24 : v = 24
  · simp [reserves,reserveKeys,touches,h24]
  by_cases h32 : v = 32
  · simp [reserves,reserveKeys,touches,h32]
  by_cases h40 : v = 40
  · simp [reserves,reserveKeys,touches,h40]
  · simp [reserves,reserveKeys,touches,Ne.symm h0,Ne.symm h8,Ne.symm h16,
      Ne.symm h24,Ne.symm h32,Ne.symm h40]

private theorem leaf_degree {v : Nat} {xs : List Nat} (unique : xs.Nodup)
    (off : ∀ x ∈ xs, v ≠ root x) : ((fans xs).filter (touches v)).length ≤ 1 := by
  let rays := (fans xs).filter (touches v)
  have keys : ((fans xs).map Prod.fst).Nodup := fans_keys xs unique
  have nd : rays.Nodup := (List.Nodup.of_map Prod.fst keys).filter _
  rw [← List.toFinset_card_of_nodup nd]
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨ap,atV⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
  obtain ⟨bp,btV⟩ := List.mem_filter.mp (List.mem_toFinset.mp hb)
  obtain ⟨x,hx,j,hj,rfl⟩ := mem_fans.mp ap
  obtain ⟨y,hy,k,hk,rfl⟩ := mem_fans.mp bp
  have left (z n : Nat) (hz : z ∈ xs) (near : touches v (twig z n) = true) :
      8*z+n = v := ((touch_iff _ _).mp near).2.resolve_right (Ne.symm (off z hz))
  have he := (left x j hx atV).trans (left y k hy btV).symm
  obtain ⟨jlo,jhi⟩ := slot_range hj
  obtain ⟨klo,khi⟩ := slot_range hk
  have eq : x = y ∧ j = k := by omega
  rcases eq with ⟨rfl,rfl⟩
  rfl

theorem pad_no_four (e : Energy) (v : Nat) : (spokes v (pad e).2).length ≠ 4 := by
  let c := Budget.normalize e
  let xs := liveNames c.2
  let k : Int := strength c
  simp only [spokes,List.length_map]
  change ((c.2.map rename ++ fans xs ++ reserves k).filter (touches v)).length ≠ 4
  by_cases present : ∃ x ∈ xs, v = root x
  · obtain ⟨x,hx,rfl⟩ := present
    have count := root_degree hx (c.2.map rename) (reserves k)
    omega
  · have off (x : Nat) (hx : x ∈ xs) : v ≠ root x := fun eq => present ⟨x,hx,eq⟩
    have none : ((c.2.map rename).filter (touches v)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr found
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      rcases ((touch_iff _ _).mp found).2 with l | r
      · exact (off s.1.1 (live_hit.mpr ⟨s,hs,Or.inl rfl⟩)) l.symm
      · exact (off s.1.2 (live_hit.mpr ⟨s,hs,Or.inr rfl⟩)) r.symm
    rw [List.filter_append,List.filter_append,none,List.nil_append,List.length_append]
    have one : ((fans xs).filter (touches v)).length ≤ 1 := leaf_degree (live_nodup c.2) off
    have two : ((reserves k).filter (touches v)).length ≤ 2 := reserved_degree v k
    omega

theorem pad_live_floor (e : Energy) : 6 ≤ fuel (pad e) := by
  let k : Int := strength (Budget.normalize e)
  have six : ∀ v ∈ [0,8,16,24,32,40], v ∈ liveNames (reserves k) := by
    change ∀ v ∈ [0,8,16,24,32,40], v ∈ [0,8,16,24,32,40]
    exact fun _ h => h
  have incl : [0,8,16,24,32,40].toFinset ⊆ (liveNames (pad e).2).toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr
    obtain ⟨r,hr,pos⟩ := live_hit.mp (six v (List.mem_toFinset.mp hv))
    exact live_hit.mpr ⟨r,List.mem_append_right _ hr,pos⟩
  have count := Finset.card_le_card incl
  rw [List.toFinset_card_of_nodup (live_nodup _)] at count
  exact count

#print axioms pad_canonical
#print axioms pad_no_four
#print axioms pad_live_floor

end CanonicalResidual.NAE.QuadraticStar.Batch.Fixed
