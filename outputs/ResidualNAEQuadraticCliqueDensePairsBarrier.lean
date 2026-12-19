import ResidualNAEQuadraticCliqueDensePairsShape

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Iteration (Feasible)

set_option maxHeartbeats 4000000

private theorem neutral_swap (k : Int) (x y : Nat) :
    neutralWeight k x y = neutralWeight k y x := by
  simp [neutralWeight,bandWeight,Bool.and_comm,eq_comm (a := x%2)]

theorem padded_weight {e : Energy} (canon : Fixed.Canonical e.2) {x y : Nat} (off : x ≠ y)
    (hx : x/2 ∈ owners e.2) (hy : y/2 ∈ owners e.2) :
    TwoClasses.lookupWeight (Budget.normalize (raw e)).2 x y =
      if x/2 = y/2 then -lockWeight e.2
      else neutralWeight (magnitude e.2) x y + keySum (e.2.map sourceRow) (edge x y) := by
  rcases lt_or_gt_of_ne off with xy | yx
  · simpa [edge,xy.le] using padded_key_ordered canon xy hx hy
  · rw [TwoClasses.lookup_comm _ x y,padded_key_ordered canon yx hy hx]
    have sorted : edge x y = (y,x) := by simp [edge,not_le_of_gt yx]
    rw [sorted,neutral_swap _ y x]
    by_cases same : x/2 = y/2
    · simp [same]
    · simp [same,Ne.symm same]

private theorem source_mass (es : List Coupling) : Budget.edgeMass (es.map sourceRow) = Budget.edgeMass es := by
  simp only [Budget.edgeMass,List.map_map]
  rfl

private theorem lock_positive (es : List Coupling) : 2*magnitude es < lockWeight es := by
  have pos := magnitude_positive es
  have h : 0 ≤ ((pairs (owners es)).length : Int) := by positivity
  nlinarith only [show lockWeight es = 4*magnitude es*((pairs (owners es)).length+1) from rfl,
    Int.mul_nonneg pos.le h,pos]

private theorem band_cases (k : Int) (x y : Nat) : neutralWeight k x y = k ∨ neutralWeight k x y = -k := by
  unfold neutralWeight bandWeight
  split <;> split <;> simp

theorem cross_weight_separated (es : List Coupling) (x y : Nat) :
    let w := neutralWeight (magnitude es) x y + keySum (es.map sourceRow) (edge x y)
    w ≠ 0 ∧ -2*magnitude es < w ∧ w < 2*magnitude es := by
  obtain ⟨low,high⟩ := key_bound (es.map sourceRow) (edge x y)
  rw [source_mass] at low high
  let k := magnitude es
  have calcK : k = 1 + (Budget.edgeMass es : Int) := rfl
  rcases band_cases k x y with p | n
  · change neutralWeight k x y + keySum (es.map sourceRow) (edge x y) ≠ 0 ∧
      -2*k < neutralWeight k x y + keySum (es.map sourceRow) (edge x y) ∧
      neutralWeight k x y + keySum (es.map sourceRow) (edge x y) < 2*k
    rw [p]
    omega
  · change neutralWeight k x y + keySum (es.map sourceRow) (edge x y) ≠ 0 ∧
      -2*k < neutralWeight k x y + keySum (es.map sourceRow) (edge x y) ∧
      neutralWeight k x y + keySum (es.map sourceRow) (edge x y) < 2*k
    rw [n]
    omega

theorem lookup_present {es : List Coupling} {x y : Nat}
    (existsWeight : TwoClasses.lookupWeight es x y ≠ 0) :
    (edge x y,TwoClasses.lookupWeight es x y) ∈ es := by
  cases got : es.find? (fun r => r.1 == edge x y) with
  | none => simp [TwoClasses.lookupWeight,got] at existsWeight
  | some r =>
    have h := List.find?_some (p := fun (r : Coupling) => r.1 == edge x y) got
    have eq : r.1 = edge x y := beq_iff_eq.mp h
    simp only [TwoClasses.lookupWeight,got,Option.map_some,Option.getD_some]
    rw [← eq,Prod.eta]
    exact List.mem_of_find?_eq_some got

theorem pad_complete {e : Energy} {x y : Nat} (off : x ≠ y)
    (hx : x/2 ∈ owners (Budget.normalize e).2) (hy : y/2 ∈ owners (Budget.normalize e).2) :
    (edge x y,TwoClasses.lookupWeight (pad e).2 x y) ∈ (pad e).2 := by
  change (edge x y,TwoClasses.lookupWeight (Budget.normalize (raw (Budget.normalize e))).2 x y) ∈ _
  apply lookup_present
  change TwoClasses.lookupWeight (Budget.normalize (raw (Budget.normalize e))).2 x y ≠ 0
  rw [padded_weight (Fixed.normalize_canonical e) off hx hy]
  by_cases same : x/2 = y/2
  · have p := lock_positive (Budget.normalize e).2
    have k := magnitude_positive (Budget.normalize e).2
    simp [same]
    omega
  · simpa [same] using (cross_weight_separated (Budget.normalize e).2 x y).1

private theorem owner_edge_mem {ns : List Nat} {x y : Nat} (hx : x/2 ∈ ns) (hy : y/2 ∈ ns) :
    (edge x y).1/2 ∈ ns ∧ (edge x y).2/2 ∈ ns := by
  unfold edge
  split
  · exact ⟨hx,hy⟩
  · exact ⟨hy,hx⟩

private theorem pair_owner_mem {ns : List Nat} {p : Key} (seen : p ∈ pairs ns) : p.1 ∈ ns ∧ p.2 ∈ ns := by
  induction ns with
  | nil => cases seen
  | cons x xs ih =>
    rw [pairs_cons,List.mem_append] at seen
    rcases seen with seen | seen
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp seen
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hu⟩
    · exact ⟨List.mem_cons_of_mem _ (ih seen).1,List.mem_cons_of_mem _ (ih seen).2⟩

private theorem raw_owners {e : Energy} {r : Coupling} (seen : r ∈ (raw e).2) :
    r.1.1/2 ∈ owners e.2 ∧ r.1.2/2 ∈ owners e.2 := by
  rcases List.mem_append.mp seen with a | across
  · rcases List.mem_append.mp a with source | lock
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp source
      have l := Iteration.live_hit.mpr ⟨t,ht,Or.inl rfl⟩
      have r := Iteration.live_hit.mpr ⟨t,ht,Or.inr rfl⟩
      simp only [sourceRow,anchor_owner,owners]
      exact ⟨List.mem_append_right _ (List.mem_map_of_mem l),List.mem_append_right _ (List.mem_map_of_mem r)⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp lock
      simpa [lockRow] using hv
  · obtain ⟨p,hp,near⟩ := List.mem_flatMap.mp across
    obtain ⟨u,v⟩ := pair_owner_mem hp
    simp only [neutralPair,List.mem_cons,List.not_mem_nil,or_false] at near
    rcases near with rfl | rfl | rfl | rfl <;>
      apply owner_edge_mem <;> simpa

theorem pad_live {e : Energy} {x : Nat} : x ∈ liveNames (pad e).2 ↔ x/2 ∈ owners (Budget.normalize e).2 := by
  constructor
  · intro seen
    have h := Budget.normalize_names (raw (Budget.normalize e)) seen
    obtain ⟨r,hr,loc⟩ := Iteration.live_hit.mp h
    have own := raw_owners hr
    rcases loc with loc | loc
    · exact loc.symm ▸ own.1
    · exact loc.symm ▸ own.2
  · intro own
    let y := if x%2 = 0 then mate (x/2) else anchor (x/2)
    have same : y/2 = x/2 := by unfold y; split <;> simp
    have off : x ≠ y := by
      intro eq
      have tags := congrArg (· % 2) eq
      by_cases h : x%2 = 0
      · have odd : y%2 = 1 := by simp [y,h]
        omega
      · have even : y%2 = 0 := by simp [y,h]
        omega
    have r := pad_complete (e := e) off own (same.symm ▸ own)
    apply Iteration.live_hit.mpr
    refine ⟨_,r,?_⟩
    unfold edge
    split <;> simp

theorem anchor_live (e : Energy) {v : Nat} (size : v < 16) : anchor v ∈ liveNames (pad e).2 :=
  pad_live.mpr (by simp only [anchor_owner,owners]; exact List.mem_append_left _ (List.mem_range.mpr size))

private theorem touching_spoke {e : Energy} {x y : Nat} (off : x ≠ y)
    (hx : x ∈ liveNames (pad e).2) (hy : y ∈ liveNames (pad e).2) :
    y ∈ (spokes x (pad e).2).map Prod.fst := by
  let w := TwoClasses.lookupWeight (pad e).2 x y
  have row := pad_complete (e := e) off (pad_live.mp hx) (pad_live.mp hy)
  refine List.mem_map.mpr ⟨(y,w),?_,rfl⟩
  apply List.mem_map.mpr
  refine ⟨(edge x y,w),List.mem_filter.mpr ⟨row,?_⟩,?_⟩
  · unfold edge
    split <;> simp [touches,off,Ne.symm off]
  · unfold edge
    split <;> simp [other,Ne.symm off]

theorem cubic_refuses (e : Energy) : Recover.Cubic.next (pad e) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro x hx
  let nearby : List Nat := [0,2,4,6,8]
  have uniq : nearby.Nodup := by decide
  have nd : (nearby.erase x).Nodup := List.Nodup.erase x uniq
  have cover : nearby.erase x ⊆ (spokes x (pad e).2).map Prod.fst := by
    intro y hy
    have off : x ≠ y := (uniq.mem_erase_iff.mp hy).1.symm
    have live : y ∈ liveNames (pad e).2 := by
      have here := (uniq.mem_erase_iff.mp hy).2
      change y ∈ [0,2,4,6,8] at here
      simp only [List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with rfl | rfl | rfl | rfl | rfl
      · exact anchor_live e (v := 0) (by decide)
      · exact anchor_live e (v := 1) (by decide)
      · exact anchor_live e (v := 2) (by decide)
      · exact anchor_live e (v := 3) (by decide)
      · exact anchor_live e (v := 4) (by decide)
    exact touching_spoke off hx live
  have large := nd.length_le_of_subset cover
  rw [List.length_map] at large
  have room : 4 ≤ (nearby.erase x).length := by
    simpa [nearby] using (List.le_length_erase (l := nearby) (a := x))
  have off : (spokes x (pad e).2).length ≠ 3 := by omega
  simp [Recover.Cubic.rewriteAt,off]

private theorem odd_source_zero (es : List Coupling) {x z : Nat} (odd : z%2 = 1) :
    keySum (es.map sourceRow) (edge x z) = 0 := by
  apply key_sum_none
  rintro r seen eq
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp seen
  have even (p : Key) : p = edge x z → p.1%2 = 1 ∨ p.2%2 = 1 := by
    rintro rfl
    unfold edge
    split <;> simp [odd]
  have h := even _ eq
  simp [sourceRow] at h

theorem no_twins {e : Energy} {x y : Nat} (off : x ≠ y)
    (hx : x ∈ liveNames (pad e).2) (hy : y ∈ liveNames (pad e).2) :
    TwoClasses.twins (pad e).2 (liveNames (pad e).2) x y = false := by
  apply Bool.eq_false_of_not_eq_true
  intro twins
  let es := (Budget.normalize e).2
  have canon := Fixed.normalize_canonical e
  by_cases same : x/2 = y/2
  · let owner := if x/2 = 0 then 1 else 0
    let z := mate owner
    have ownerSmall : owner < 16 := by unfold owner; split <;> decide
    have ownerOff : x/2 ≠ owner := by unfold owner; split <;> omega
    have hzOwn : z/2 ∈ owners es := by
      simp only [z,mate_owner,owners]
      exact List.mem_append_left _ (List.mem_range.mpr ownerSmall)
    have hz := (pad_live (e := e) (x := z)).mpr hzOwn
    have zx : z ≠ x := by
      intro eq
      have sameOwner : x/2 = mate owner/2 := congrArg (· / 2) eq.symm
      exact ownerOff (sameOwner.trans (mate_owner owner))
    have zy : z ≠ y := by
      intro eq
      have sameOwner : y/2 = mate owner/2 := congrArg (· / 2) eq.symm
      exact ownerOff (same.trans (sameOwner.trans (mate_owner owner)))
    have bothX : x/2 ≠ z/2 := by simpa [z] using ownerOff
    have bothY : y/2 ≠ z/2 := same ▸ bothX
    have wx := padded_weight canon zx.symm (pad_live.mp hx) hzOwn
    have wy := padded_weight canon zy.symm (pad_live.mp hy) hzOwn
    have equal := TwoClasses.twins_iff.mp twins z hz zx zy
    change TwoClasses.lookupWeight (Budget.normalize (raw (Budget.normalize e))).2 x z =
      TwoClasses.lookupWeight (Budget.normalize (raw (Budget.normalize e))).2 y z at equal
    have odd : z%2 = 1 := mate_tag _
    rw [wx,wy,ite_eq_right bothX,ite_eq_right bothY,odd_source_zero es odd,odd_source_zero es odd,
      add_zero,add_zero] at equal
    change neutralWeight (magnitude es) x z = neutralWeight (magnitude es) y z at equal
    have opposite : x%2 = 0 ∧ y%2 = 1 ∨ x%2 = 1 ∧ y%2 = 0 := by omega
    have nonzero : bandWeight (magnitude es) (y/2) (z/2) ≠ 0 := by
      have h := magnitude_positive es
      unfold bandWeight
      split <;> omega
    apply nonzero
    rcases opposite with ⟨a,b⟩ | ⟨a,b⟩
    · have bad : -bandWeight (magnitude es) (y/2) (z/2) = bandWeight (magnitude es) (y/2) (z/2) := by
        simpa [neutralWeight,same,odd,a,b] using equal
      omega
    · have bad : bandWeight (magnitude es) (y/2) (z/2) = -bandWeight (magnitude es) (y/2) (z/2) := by
        simpa [neutralWeight,same,odd,a,b] using equal
      omega
  · let z := if x%2 = 0 then mate (x/2) else anchor (x/2)
    have owner : z/2 = x/2 := by unfold z; split <;> simp
    have zx : z ≠ x := by
      intro eq
      have tags := congrArg (· % 2) eq
      by_cases h : x%2 = 0
      · have odd : z%2 = 1 := by simp [z,h]
        omega
      · have even : z%2 = 0 := by simp [z,h]
        omega
    have zy : z ≠ y := fun eq => same (owner.symm.trans (congrArg (· / 2) eq))
    have hzOwn : z/2 ∈ owners es := owner.symm ▸ pad_live.mp hx
    have hz := (pad_live (e := e) (x := z)).mpr hzOwn
    have wx := padded_weight canon zx.symm (pad_live.mp hx) hzOwn
    have wy := padded_weight canon zy.symm (pad_live.mp hy) hzOwn
    have equal := TwoClasses.twins_iff.mp twins z hz zx zy
    change TwoClasses.lookupWeight (Budget.normalize (raw (Budget.normalize e))).2 x z =
      TwoClasses.lookupWeight (Budget.normalize (raw (Budget.normalize e))).2 y z at equal
    rw [wx,wy,ite_eq_left owner.symm,ite_eq_right (show y/2 ≠ z/2 by omega)] at equal
    change -(lockWeight es) = neutralWeight (magnitude es) y z + keySum (es.map sourceRow) (edge y z) at equal
    have bound := (cross_weight_separated es y z).2.1
    have large := lock_positive es
    omega

private theorem twin_filter {e : Energy} {v : Nat} (live : v ∈ liveNames (pad e).2) :
    (liveNames (pad e).2).filter (TwoClasses.twins (pad e).2 (liveNames (pad e).2) v) = [v] := by
  have perm : ((liveNames (pad e).2).filter (TwoClasses.twins (pad e).2 (liveNames (pad e).2) v)).Perm [v] := by
    apply (List.perm_ext_iff_of_nodup ((Iteration.live_nodup _).sublist List.filter_sublist) (by simp)).mpr
    intro u
    rw [List.mem_filter,List.mem_singleton]
    constructor
    · intro ⟨hu,test⟩
      by_contra ne
      rw [no_twins (Ne.symm ne) live hu] at test
      cases test
    · rintro rfl
      exact ⟨live,TwoClasses.twins_iff.mpr (fun _ _ _ _ => rfl)⟩
  exact List.perm_singleton.mp perm

private theorem singleton_found {e : Energy} {v : Nat} (live : v ∈ liveNames (pad e).2) :
    ([v],(0 : Int)) ∈ ParityQuotient.discover (pad e).2 := by
  have h : [v] ∈ ParityQuotient.classes (pad e).2 (liveNames (pad e).2) :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨v,live,twin_filter live⟩)
  exact List.mem_map.mpr ⟨[v],h,by simp [ParityQuotient.withinWeight]⟩

private theorem influence_positive {es : List Coupling} {bs : ParityQuotient.Blocks}
    {b c : ParityQuotient.Block} (seen : c ∈ bs) (nonzero : ParityQuotient.cross es b c ≠ 0) :
    0 < ParityQuotient.incident (ParityQuotient.cross es) b bs := by
  unfold ParityQuotient.incident
  have atC : 0 < ((ParityQuotient.cross es b c).natAbs : Int) := by omega
  induction bs with
  | nil => simp at seen
  | cons r rs ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · have lo : 0 ≤ (rs.map (fun j => ((ParityQuotient.cross es b j).natAbs : Int))).sum :=
        List.sum_nonneg (fun _ h => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; positivity)
      exact add_pos_of_pos_of_nonneg atC lo
    · exact add_pos_of_nonneg_of_pos (Int.natCast_nonneg _) (ih later)

theorem parity_refuses (e : Energy) : ParityQuotient.reduce (pad e) = none := by
  let es := (pad e).2
  let bs := ParityQuotient.discover es
  have a0 := anchor_live e (v := 0) (by decide)
  have a1 := anchor_live e (v := 1) (by decide)
  have distinct : anchor 0 ≠ anchor 1 := by decide
  have weight := padded_weight (Fixed.normalize_canonical e) distinct (pad_live.mp a0) (pad_live.mp a1)
  have bound := (cross_weight_separated (Budget.normalize e).2 (anchor 0) (anchor 1)).1
  have nonzero : ParityQuotient.cross es ([anchor 0],0) ([anchor 1],0) ≠ 0 := by
    change TwoClasses.lookupWeight (Budget.normalize (raw (Budget.normalize e))).2 (anchor 0) (anchor 1) ≠ 0
    rw [weight,ite_eq_right (by simp)]
    exact bound
  have pos := influence_positive (singleton_found a1) nonzero
  have reject : ParityQuotient.dominant es bs = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have h := List.all_eq_true.mp yes ([anchor 0],0) (singleton_found a0)
    exact not_le_of_gt pos (of_decide_eq_true h)
  have norm : Budget.normalize (pad e) = pad e := Fixed.normalize_id (Fixed.normalize_canonical _)
  simp [ParityQuotient.reduce,norm,reject,es,bs]

#print axioms padded_weight
#print axioms pad_complete
#print axioms pad_live
#print axioms cubic_refuses
#print axioms no_twins
#print axioms parity_refuses

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
