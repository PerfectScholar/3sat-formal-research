import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitLightPrices
import ResidualNAEQuadraticCliqueSymmetricPairMixedObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open DensePairs.SoftLock.PairBand (endpoints)

set_option maxHeartbeats 850000

private theorem price_has_pair {es : List Coupling} {w : Int} (price : w ∈ prices es) : ∃ p, p ∈ matching es w := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp price)
  exact ⟨r.1,mem_matching.mpr (List.mem_filter.mp hr).1⟩

private theorem normalized_wire_lanes {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {u v : Nat}
    (wire : (u,v) ∈ wires m) :
    let es := (Budget.normalize (output m).1).2
    TwoClasses.lookupWeight es (2*u) (2*v) = -2*strength m ∧
      TwoClasses.lookupWeight es (2*u+1) (2*v) = 2*strength m := by
  have next := (wire_nodes wire).2.2
  have apart : u ≠ v := by omega
  have row : ((u,v),-2*strength m) ∈ (split m).2 := List.mem_append_right _ (List.mem_map_of_mem wire)
  have parallel := normalized_bond_lookup proper apart row rfl false false
  have crossed := normalized_bond_lookup proper apart row rfl true false
  exact ⟨by simpa [endpointAt] using parallel,by simpa [endpointAt] using crossed⟩

private theorem wire_mixed_mismatch {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {u v : Nat}
    (wire : (u,v) ∈ wires m) :
    let es := (Budget.normalize (output m).1).2
    TwoClasses.lookupWeight es (pairOf u).1 (2*v) ≠ TwoClasses.lookupWeight es (pairOf u).2 (2*v) := by
  let es := (Budget.normalize (output m).1).2
  have lanes := normalized_wire_lanes proper wire
  change TwoClasses.lookupWeight es (2*u) (2*v) ≠ TwoClasses.lookupWeight es (2*u+1) (2*v)
  rw [lanes.1,lanes.2]
  unfold strength
  omega

theorem other_heavy_price_mixed_witness {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {w : Int}
    (heavy : w < -2*strength m) (other : w ≠ -4*strength m)
    (price : w ∈ prices (Budget.normalize (output m).1).2) :
    let es := (Budget.normalize (output m).1).2
    let ps := matching es w
    ∃ p ∈ ps, ∃ z ∉ endpoints ps, TwoClasses.lookupWeight es p.1 z ≠ TwoClasses.lookupWeight es p.2 z := by
  let es := (Budget.normalize (output m).1).2
  let ps := matching es w
  have sub : ps ⊆ (vertices m).map (fun v => pairOf (atCopy m v 0)) := other_heavy_roster_at_starts proper heavy other
  obtain ⟨p,hp⟩ := price_has_pair price
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (sub hp)
  let z := 2*atCopy m v 1
  have room : 1 < span m := by unfold span; omega
  have out : z ∉ endpoints ps := by
    intro chosen
    obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp (show z ∈ endpoints ps from chosen)
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (sub hq)
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
    have homeZero := copy_mod (m := m) (v := u) (span_pos m)
    have homeOne := copy_mod (m := m) (v := v) room
    have calcZ : (z/2)%span m = 1 := by
      change (2*atCopy m v 1/2)%span m = 1
      rwa [show 2*atCopy m v 1/2 = atCopy m v 1 by omega]
    have divided : z/2 = atCopy m u 0 := by
      change z = (pairOf (atCopy m u 0)).1 ∨ z = (pairOf (atCopy m u 0)).2 at hit
      simp only [pairOf] at hit
      omega
    rw [divided,homeZero] at calcZ
    omega
  exact ⟨_,hp,z,out,wire_mixed_mismatch proper (wire_present (i := 0) hv room)⟩

private theorem last_lock_price {m : Model} {v : Nat} (hv : v ∈ vertices m) :
    summedWeight (output m).1.2 (pairOf (atCopy m v (span m-1))) = -2*strength m := by
  have wide : 2 ≤ span m := by unfold span; omega
  have read := split_lock_coefficient hv (by omega : span m-1 < span m)
  dsimp only at read
  simpa only [ite_eq_right (by omega : span m-1 ≠ 0),ite_eq_right (by omega : ¬span m-1+1 < span m),
    ite_eq_left (by omega : 0 < span m-1),zero_add] using read

theorem highest_price_mixed_witness {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    {v : Nat} (hv : v ∈ vertices m) (wide : 3 ≤ span m) :
    let es := (Budget.normalize (output m).1).2
    let ps := matching es (-4*strength m)
    ∃ p ∈ ps, ∃ z ∉ endpoints ps, TwoClasses.lookupWeight es p.1 z ≠ TwoClasses.lookupWeight es p.2 z := by
  let es := (Budget.normalize (output m).1).2
  let ps := matching es (-4*strength m)
  let i := span m-2
  let u := atCopy m v i
  let last := atCopy m v (span m-1)
  have nonzero : 0 < i := by dsimp [i]; omega
  have beforeEnd : i+1 < span m := by dsimp [i]; omega
  have succ : i+1 = span m-1 := by dsimp [i]; omega
  have p : pairOf u ∈ ps := (mem_matching (es := es) (p := pairOf u) (w := -4*strength m)).mpr
    (normalized_inner_lock hv nonzero beforeEnd)
  have lastMissing : pairOf last ∉ ps := by
    intro yes
    have row : (pairOf last,-4*strength m) ∈ es := mem_matching.mp yes
    have coeff := ((normalize_row_iff (e := (output m).1) (compile_row_sorted m) _ _).mp row).2.2
    change -4*strength m = summedWeight (output m).1.2 (pairOf (atCopy m v (span m-1))) at coeff
    rw [last_lock_price hv] at coeff
    unfold strength at coeff
    omega
  have out : 2*last ∉ endpoints ps := by
    intro hit
    obtain ⟨q,hq,found⟩ := List.mem_flatMap.mp (show 2*last ∈ endpoints ps from hit)
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (highest_lock_roster_subset proper hq)
    simp only [pairOf,List.mem_cons,List.mem_nil_iff,or_false] at found
    have equal : d = last := by omega
    exact lastMissing (equal ▸ hq)
  have wire : (u,last) ∈ wires m := by simpa only [succ] using wire_present hv beforeEnd
  exact ⟨pairOf u,p,2*last,out,wire_mixed_mismatch proper wire⟩

private theorem copied_home {m : Model} {u : Nat} (h : u ∈ copyNames m) : u/span m ∈ vertices m := by
  obtain ⟨v,hv,near⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp near
  rwa [copy_div (List.mem_range.mp hj)]

private theorem slot_maximum {ps : List Key} (h : ∃ p, p ∈ ps) (span : Nat) :
    ∃ x ∈ endpoints ps, ∀ y ∈ endpoints ps, (y/2)%span ≤ (x/2)%span := by
  obtain ⟨p,hp⟩ := h
  let slots := (endpoints ps).map (fun x => (x/2)%span)
  have live : (p.1/2)%span ∈ slots := List.mem_map_of_mem (endpoint_used hp).1
  obtain ⟨n,top⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem live)
  obtain ⟨inside,highest⟩ := List.max?_eq_some_iff.mp top
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inside
  exact ⟨x,hx,fun y hy => highest ((y/2)%span) (List.mem_map_of_mem hy)⟩

private theorem touch_swap {bs : List Coupling} {u v : Nat} (h : Touch bs u v) : Touch bs v u := by
  obtain ⟨r,hr,eq⟩ := h
  exact ⟨r,hr,((DensePairs.edge_matches v u u v).mpr (.inr ⟨rfl,rfl⟩)).trans eq⟩

private theorem light_successor_witness {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {ps : List Key}
    {x y : Nat} (link : Touch (lifted m).2 (y/2) (x/2)) (home : (y/2)/span m ≠ (x/2)/span m)
    (room : (x/2)%span m+1 < span m) (maximal : ∀ a ∈ endpoints ps, (a/2)%span m ≤ (x/2)%span m) :
    let es := (Budget.normalize (output m).1).2
    ∃ z ∉ endpoints ps, TwoClasses.lookupWeight es x z ≠ TwoClasses.lookupWeight es y z := by
  let es := (Budget.normalize (output m).1).2
  let v := (x/2)/span m
  let i := (x/2)%span m
  let next := atCopy m v (i+1)
  let z := 2*next
  have chosen : v ∈ vertices m := copied_home (moved_pair_named link).2
  have slot : next%span m = i+1 := copy_mod room
  have locate : next/span m = v := copy_div room
  have index : z/2 = next := by dsimp only [z]; omega
  have absent : z ∉ endpoints ps := by
    intro used
    have le := maximal z used
    rw [index,slot] at le
    change i+1 ≤ i at le
    omega
  have u : atCopy m v i = x/2 := by
    dsimp only [atCopy,v,i]
    exact Nat.div_add_mod' (x/2) (span m)
  have w : (x/2,next) ∈ wires m := by
    rw [← u]
    exact wire_present chosen room
  have lanes := normalized_wire_lanes proper w
  have nonzero : TwoClasses.lookupWeight es x z ≠ 0 := by
    have evenOrOdd : x = 2*(x/2) ∨ x = 2*(x/2)+1 := by omega
    rcases evenOrOdd with even | odd
    · have h : TwoClasses.lookupWeight es (2*(x/2)) z = -2*strength m := lanes.1
      rw [← even] at h
      rw [h]
      unfold strength
      omega
    · have h : TwoClasses.lookupWeight es (2*(x/2)+1) z = 2*strength m := lanes.2
      rw [← odd] at h
      rw [h]
      unfold strength
      omega
  have clear : TwoClasses.lookupWeight es y z = 0 := by
    have differ : (y/2)/span m ≠ (z/2)/span m := by rwa [index,locate]
    have apart : y/2 ≠ z/2 := fun eq => differ (congrArg (· / span m) eq)
    have far : x/2 ≠ z/2 := by
      intro eq
      have coord := congrArg (· % span m) eq
      rw [index,slot] at coord
      change i = i+1 at coord
      omega
    exact normalized_lookup_no_contact proper apart (no_third_cross_contact link far differ)
  exact ⟨z,absent,by rwa [clear]⟩

theorem light_price_mixed_witness {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    (positive : ∀ d ∈ m.1, 0 ≤ d.2) {w : Int} (over : -2*strength m < w) (negative : w < 0)
    (price : w ∈ prices (Budget.normalize (output m).1).2) :
    let es := (Budget.normalize (output m).1).2
    let ps := matching es w
    ∃ p ∈ ps, ∃ z ∉ endpoints ps, TwoClasses.lookupWeight es p.1 z ≠ TwoClasses.lookupWeight es p.2 z := by
  let ps := matching (Budget.normalize (output m).1).2 w
  obtain ⟨x,used,maximal⟩ := slot_maximum (ps := ps) (price_has_pair price) (span m)
  obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp (show x ∈ endpoints ps from used)
  obtain ⟨touch,homes,roomLeft,roomRight⟩ := light_price_moved_pair proper positive over negative hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with rfl | rfl
  · obtain ⟨z,out,unequal⟩ := light_successor_witness (ps := ps) proper (touch_swap touch) homes.symm roomLeft maximal
    exact ⟨p,hp,z,out,unequal⟩
  · obtain ⟨z,out,unequal⟩ := light_successor_witness (ps := ps) proper touch homes roomRight maximal
    exact ⟨p,hp,z,out,unequal.symm⟩

theorem mixed_prices_screen {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) (positive : ∀ d ∈ m.1, 0 ≤ d.2)
    {w : Int} (price : w ∈ prices (Budget.normalize (output m).1).2) (notWire : w ≠ -2*strength m)
    (notInner : w ≠ -4*strength m) :
    let es := (Budget.normalize (output m).1).2
    hasMixedMismatch es (matching es w) = true := by
  have negative : w < 0 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp price)
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  apply (has_mixed_mismatch_iff _ _).mpr
  by_cases heavy : w < -2*strength m
  · exact other_heavy_price_mixed_witness proper heavy notInner price
  · exact light_price_mixed_witness proper positive (by omega : -2*strength m < w) negative price

#print axioms other_heavy_price_mixed_witness
#print axioms highest_price_mixed_witness
#print axioms light_price_mixed_witness
#print axioms mixed_prices_screen

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
