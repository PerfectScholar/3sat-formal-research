import ResidualNAEQuadraticCliqueDensePairsSoftLock

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Recover

set_option maxHeartbeats 4900000

theorem rawAt_ordered {e : Energy} (canon : Fixed.Canonical e.2) (m : Int) :
    ∀ r ∈ (rawAt m e).2, r.1.1 < r.1.2 := by
  have same : ((rawAt m e).2.map Prod.fst) = ((DensePairs.raw e).2.map Prod.fst) := by
    simp only [rawAt,DensePairs.raw,List.map_append,List.map_map,Function.comp_def,lockRow]
  intro r hr
  have key := List.mem_map_of_mem (f := Prod.fst) hr
  rw [same] at key
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp key
  rw [← eq]
  exact raw_ordered canon s hs

private theorem normalize_target {e : Energy} (order : ∀ r ∈ e.2, r.1.1 < r.1.2) :
    (Budget.normalize e).1 = e.1 := by
  let ts := e.2.map (Budget.moved [])
  have off (t : Term) (ht : t ∈ aggregate ts) : t.1 ≠ [] := by
    obtain ⟨⟨o,ho,key⟩,_⟩ := mem_aggregate ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
    rw [moved_key (order _ hr)] at key
    rw [← key]
    simp
  have empty : (aggregate ts).filter (fun t => t.1.isEmpty) = [] :=
    List.filter_eq_nil_iff.mpr (fun t h yes => off t h (List.isEmpty_iff.mp yes))
  change e.1 - weightAt (aggregate ts) [] = e.1
  simp [weightAt,empty]

theorem pad_target (e : Energy) :
    (pad e).1 = (Budget.normalize e).1 -
      strength (Budget.normalize e).2 * ((owners (Budget.normalize e).2).length : Int) :=
  normalize_target (rawAt_ordered (Fixed.normalize_canonical e) _)

private theorem weight_delta_ordered {e : Energy} (canon : Fixed.Canonical e.2) (m : Int)
    {x y : Nat} (order : x < y) :
    TwoClasses.lookupWeight (Budget.normalize (rawAt m e)).2 x y =
      TwoClasses.lookupWeight (Budget.normalize (DensePairs.raw e)).2 x y +
        if x/2 = y/2 ∧ x/2 ∈ owners e.2 then lockWeight e.2 - m else 0 := by
  rw [normalized_key (rawAt_ordered canon m) order,normalized_key (raw_ordered canon) order]
  simp only [rawAt,DensePairs.raw,key_sum_append]
  rw [lock_key (owners_nodup e.2) m order,lock_key (owners_nodup e.2) (lockWeight e.2) order]
  split <;> ring

theorem weight_eq (e : Energy) {x y : Nat} (off : x ≠ y) :
    TwoClasses.lookupWeight (pad e).2 x y =
      if x/2 = y/2 ∧ x/2 ∈ owners (Budget.normalize e).2 then -strength (Budget.normalize e).2
        else TwoClasses.lookupWeight (DensePairs.pad e).2 x y := by
  let c := Budget.normalize e
  have left (u v : Nat) (order : u < v) :
      TwoClasses.lookupWeight (pad e).2 u v =
        if u/2 = v/2 ∧ u/2 ∈ owners c.2 then -strength c.2
          else TwoClasses.lookupWeight (DensePairs.pad e).2 u v := by
    change TwoClasses.lookupWeight (Budget.normalize (rawAt (strength c.2) c)).2 u v = _
    rw [weight_delta_ordered (Fixed.normalize_canonical e) _ order]
    change TwoClasses.lookupWeight (DensePairs.pad e).2 u v + _ = _
    by_cases inside : u/2 = v/2 ∧ u/2 ∈ owners c.2
    · rw [ite_eq_left inside,ite_eq_left inside]
      have w := padded_weight (Fixed.normalize_canonical e) order.ne inside.2 (inside.1 ▸ inside.2)
      change TwoClasses.lookupWeight (DensePairs.pad e).2 u v = _ at w
      rw [ite_eq_left inside.1] at w
      rw [w]
      ring
    · have notInside : ¬(u/2 = v/2 ∧ u/2 ∈ owners (Budget.normalize e).2) := inside
      rw [ite_eq_right notInside,ite_eq_right inside,add_zero]
  rcases lt_or_gt_of_ne off with order | order
  · exact left x y order
  · change _ = (if x/2 = y/2 ∧ x/2 ∈ owners c.2 then -strength c.2 else _)
    rw [TwoClasses.lookup_comm _ x y,left y x order,TwoClasses.lookup_comm (DensePairs.pad e).2 y x]
    by_cases eq : x/2 = y/2
    · simp [eq]
    · simp [eq,Ne.symm eq]

theorem locked_weight (e : Energy) {v : Nat} (inside : v ∈ owners (Budget.normalize e).2) :
    ( (anchor v,mate v), -strength (Budget.normalize e).2) ∈ (pad e).2 := by
  have sep : anchor v < mate v := by simp [anchor,mate]
  have hit := weight_eq e sep.ne
  simp only [anchor_owner,mate_owner,inside,and_self,↓reduceIte] at hit
  have nonzero : -strength (Budget.normalize e).2 ≠ 0 := by
    have h := magnitude_positive (Budget.normalize e).2
    simp [strength,h.ne']
  have row := lookup_present (show TwoClasses.lookupWeight (pad e).2 (anchor v) (mate v) ≠ 0 from hit.symm ▸ nonzero)
  simpa only [hit,edge,sep.le,↓reduceIte] using row

private theorem key_member {xs : List Coupling} (canon : Fixed.Canonical xs) {p : Key} (order : p.1 < p.2) :
    p ∈ xs.map Prod.fst ↔ TwoClasses.lookupWeight xs p.1 p.2 ≠ 0 := by
  have k : edge p.1 p.2 = p := by simp [edge,order.le]
  constructor
  · intro seen
    obtain ⟨r,hr,equal⟩ := List.mem_map.mp seen
    have find := Recover.find_key (key := Prod.fst) canon.1 hr
    rw [TwoClasses.lookupWeight,k,← equal,find]
    exact (canon.2 r hr).2
  · intro h
    exact List.mem_map.mpr ⟨_,lookup_present h,k⟩

theorem sign_support (e : Energy) {x y : Nat} (off : x ≠ y) :
    (TwoClasses.lookupWeight (pad e).2 x y ≠ 0 ↔ TwoClasses.lookupWeight (DensePairs.pad e).2 x y ≠ 0) ∧
      (0 < TwoClasses.lookupWeight (pad e).2 x y ↔ 0 < TwoClasses.lookupWeight (DensePairs.pad e).2 x y) := by
  let c := Budget.normalize e
  rw [weight_eq e off]
  by_cases locks : x/2 = y/2 ∧ x/2 ∈ owners (Budget.normalize e).2
  · have old := padded_weight (Fixed.normalize_canonical e) off locks.2 (locks.1 ▸ locks.2)
    change TwoClasses.lookupWeight (DensePairs.pad e).2 x y = _ at old
    rw [ite_eq_left locks,old,ite_eq_left locks.1]
    have positive := magnitude_positive (Budget.normalize e).2
    have lock : 0 < lockWeight (Budget.normalize e).2 := by unfold lockWeight; positivity
    have soft : 0 < strength (Budget.normalize e).2 := by unfold strength; positivity
    constructor <;> constructor <;> intro h <;> omega
  · rw [ite_eq_right locks]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem keys_perm (e : Energy) :
    ((pad e).2.map Prod.fst).Perm ((DensePairs.pad e).2.map Prod.fst) := by
  have first : Fixed.Canonical (pad e).2 := Fixed.normalize_canonical _
  have second : Fixed.Canonical (DensePairs.pad e).2 := Fixed.normalize_canonical _
  apply (List.perm_ext_iff_of_nodup first.1 second.1).mpr
  intro p
  have left (seen : p ∈ (pad e).2.map Prod.fst) : p.1 < p.2 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
    exact (first.2 r hr).1
  have right (seen : p ∈ (DensePairs.pad e).2.map Prod.fst) : p.1 < p.2 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
    exact (second.2 r hr).1
  constructor
  · intro seen
    exact (key_member second (left seen)).mpr
      ((sign_support e (left seen).ne).1.mp ((key_member first (left seen)).mp seen))
  · intro seen
    exact (key_member first (right seen)).mpr
      ((sign_support e (right seen).ne).1.mpr ((key_member second (right seen)).mp seen))

theorem live_eq {e : Energy} {v : Nat} : v ∈ liveNames (pad e).2 ↔ v ∈ liveNames (DensePairs.pad e).2 := by
  have event (xs : List Coupling) : v ∈ liveNames xs ↔ ∃ p ∈ xs.map Prod.fst, v = p.1 ∨ v = p.2 := by
    constructor
    · intro h
      obtain ⟨r,hr,loc⟩ := Iteration.live_hit.mp h
      exact ⟨r.1,List.mem_map_of_mem hr,loc⟩
    · rintro ⟨p,seen,loc⟩
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
      exact Iteration.live_hit.mpr ⟨r,hr,loc⟩
  rw [event,event]
  exact exists_congr (fun p => and_congr_left' (keys_perm e).mem_iff)

theorem cubic_refuses (e : Energy) : Cubic.next (pad e) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro v live
  have degree (xs : List Coupling) : (spokes v xs).length =
      ((xs.map Prod.fst).filter fun p => touches v (p,0)).length := by
    simp only [spokes,List.length_map,List.filter_map]
    rfl
  have counts : (spokes v (pad e).2).length = (spokes v (DensePairs.pad e).2).length := by
    rw [degree,degree]
    exact ((keys_perm e).filter _).length_eq
  have notThree : (spokes v (pad e).2).length ≠ 3 := by
    intro three
    have old : (spokes v (DensePairs.pad e).2).length = 3 := counts.symm.trans three
    obtain ⟨result,hit⟩ := Cubic.canonical_cubic_total (Fixed.normalize_canonical _) old
    have none := List.findSome?_eq_none_iff.mp (DensePairs.cubic_refuses e) v (live_eq.mp live)
    change Cubic.rewriteAt (DensePairs.pad e) v = some result at hit
    rw [hit] at none
    cases none
  simp [Cubic.rewriteAt,notThree]

#print axioms pad_target
#print axioms weight_eq
#print axioms sign_support
#print axioms keys_perm
#print axioms cubic_refuses

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
