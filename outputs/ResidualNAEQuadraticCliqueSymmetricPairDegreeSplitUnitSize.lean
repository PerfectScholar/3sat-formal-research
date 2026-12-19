import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitGraph

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

set_option maxHeartbeats 1700000

theorem unit_terms_length (m : Model) : (unitTerms m).length = magnitude m := by
  simp [unitTerms,magnitude,List.length_flatMap]

private theorem length_flatMap_bounded {α β : Type} {xs : List α} {f : α → List β} {k : Nat}
    (bound : ∀ i ∈ xs, (f i).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
  rw [List.length_flatMap]
  have le : (xs.map fun i => (f i).length).sum ≤ (xs.map fun _ => k).sum :=
    List.sum_le_sum bound
  simpa [List.map_const',List.sum_replicate,Nat.mul_comm] using le

theorem events_length_bound {n : Nat} (label : Fin n → Nat) :
    (events label).length ≤ n*(width n-1)+n*n := by
  have wires : ((List.finRange n).flatMap fun i => (List.range (width n-1)).map (SyncEvent.wire i ·)).length ≤
      (List.finRange n).length*(width n-1) :=
    length_flatMap_bounded (fun _ _ => by simp)
  have contacts : ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun j => decide (i < j) && (label i == label j)).map (SyncEvent.contact i ·)).length ≤
      (List.finRange n).length*n :=
    length_flatMap_bounded (fun i _ => by
      rw [List.length_map]
      simpa only [List.length_finRange] using (List.length_filter_le (l := List.finRange n) (p := fun j => decide (i < j) && (label i == label j))))
  simpa [events] using Nat.add_le_add wires contacts

private theorem unit_model_sizes (ts : List UnitTerm) :
    (unitModel ts).1.length ≤ ts.length+2*(syncKeys ts).length ∧
      (unitModel ts).2.length ≤ ts.length+(syncKeys ts).length := by
  have diagonals := length_flatMap_bounded (xs := List.finRange ts.length)
    (f := terminalDiagonals ts) (k := 1) (fun i _ => by cases h : ts[i.val] <;> simp [terminalDiagonals,h])
  have interactions := length_flatMap_bounded (xs := List.finRange ts.length)
    (f := terminalInteractions ts) (k := 1) (fun i _ => by cases h : ts[i.val] <;> simp [terminalInteractions,h])
  have glue : (glueCharges 2 (syncKeys ts)).length = 2*(syncKeys ts).length := by
    simp [glueCharges,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  simp only [List.length_finRange,mul_one] at diagonals interactions
  simp only [unitModel,List.length_append,glue,glueBonds,List.length_map]
  exact ⟨Nat.add_le_add_right diagonals _,Nat.add_le_add_right interactions _⟩

private theorem compile_length (m : Model) : (compile m).length = m.1.length+4*m.2.length := by
  simp [compile,bondRows,DensePairs.SoftLock.PairBand.linkRows,List.length_flatMap,List.map_const',
    List.sum_replicate,Nat.mul_comm]

theorem unit_frame_size (m : Model) :
    let t := magnitude m
    let n := 2*t
    let s := n*(width n-1)+n*n
    (unitFrame m).1.2.length ≤ 5*t+6*s ∧ (unitFrame m).2.length ≤ 3*t+4*s := by
  let ts := unitTerms m
  let mm := unitModel ts
  have sizes := unit_model_sizes ts
  have roster : (vertices mm).length ≤ mm.1.length+2*mm.2.length := by
    unfold vertices
    apply (List.eraseDups_sublist _).length_le.trans
    simp [List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  have s : (syncKeys ts).length ≤ 2*ts.length*(width (2*ts.length)-1)+(2*ts.length)*(2*ts.length) := by
    simpa only [syncKeys,List.length_map] using events_length_bound (termLabel ts)
  change mm.1.length ≤ ts.length+2*(syncKeys ts).length ∧ mm.2.length ≤ ts.length+(syncKeys ts).length at sizes
  have terms : ts.length = magnitude m := unit_terms_length m
  rw [terms] at s sizes
  change (compile mm).length ≤ _ ∧ ((vertices mm).map pairOf).length ≤ _
  rw [compile_length,List.length_map]
  omega

theorem address_bounded {n : Nat} (i : Fin n) {j : Nat} (room : j < width n) :
    address i j < n*width n := by
  have next : i.val+1 ≤ n := i.isLt
  have off := Nat.mul_le_mul_right (width n) next
  simp only [Nat.add_mul,one_mul] at off
  unfold address
  omega

private theorem unit_node_bounded (ts : List UnitTerm) {u : Nat} (h : u ∈ vertices (unitModel ts)) :
    u < (2*ts.length)*width (2*ts.length) := by
  have terminalSmall (i : Fin (2*ts.length)) :
      terminal i < (2*ts.length)*width (2*ts.length) :=
    address_bounded i (by unfold width; omega)
  have syncSmall (e : SyncEvent (2*ts.length)) (used : e ∈ events (termLabel ts)) :
      (ends e).1 < (2*ts.length)*width (2*ts.length) ∧ (ends e).2 < (2*ts.length)*width (2*ts.length) := by
    have good := event_valid used
    cases e with
    | wire i j =>
      change j+1 < width (2*ts.length) at good
      exact ⟨address_bounded i (by omega),address_bounded i good⟩
    | contact i j =>
      exact ⟨address_bounded i (left_room j),address_bounded j (right_room good.1)⟩
  have glueSmall (v : Key) (hv : v ∈ syncKeys ts) :
      v.1 < (2*ts.length)*width (2*ts.length) ∧ v.2 < (2*ts.length)*width (2*ts.length) := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact syncSmall e he
  rw [vertices,List.mem_eraseDups] at h
  rcases List.mem_append.mp h with hu | hb
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    rcases List.mem_append.mp hd with ht | hg
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
      cases hx : ts[i.val] <;> simp [terminalDiagonals,hx] at hi
      subst d
      exact terminalSmall _
    · obtain ⟨v,hv,hd⟩ := List.mem_flatMap.mp hg
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
      rcases hd with rfl | rfl
      · exact (glueSmall v hv).1
      · exact (glueSmall v hv).2
  · obtain ⟨r,hr,hu⟩ := List.mem_flatMap.mp hb
    have small : r.1.1 < (2*ts.length)*width (2*ts.length) ∧ r.1.2 < (2*ts.length)*width (2*ts.length) := by
      rcases List.mem_append.mp hr with ht | hg
      · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
        cases hx : ts[i.val] <;> simp [terminalInteractions,hx] at hi
        subst r
        exact ⟨terminalSmall _,terminalSmall _⟩
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
        exact glueSmall v hv
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu
    rcases hu with rfl | rfl
    · exact small.1
    · exact small.2

theorem unit_frame_roster_bounded (m : Model) :
    ∀ p ∈ (unitFrame m).2, p.2 < 2*((2*magnitude m)*width (2*magnitude m)) := by
  intro p hp
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  have small := unit_node_bounded (unitTerms m) hu
  rw [unit_terms_length] at small
  change 2*u+1 < _
  omega

private theorem constant_charge_bound (ds : Charges) (small : ∀ d ∈ ds, d.2.natAbs ≤ 2) :
    (constant ds).natAbs ≤ 4*ds.length := by
  induction ds with
  | nil => decide
  | cons d rest ih =>
    have head := small d List.mem_cons_self
    have tail := ih (fun r hr => small r (List.mem_cons_of_mem _ hr))
    change ((-2)*d.2+constant rest).natAbs ≤ 4*(rest.length+1)
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,show (-2 : Int).natAbs = 2 from rfl]
    omega

theorem unit_frame_threshold_bound (m : Model) :
    let t := magnitude m
    let n := 2*t
    let s := n*(width n-1)+n*n
    (unitFrame m).1.1.natAbs ≤ 4*t+8*s+1 := by
  let ts := unitTerms m
  let ds := (unitModel ts).1
  have small (d : Nat × Int) (hd : d ∈ ds) : d.2.natAbs ≤ 2 := by
    rcases List.mem_append.mp hd with unit | glue
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp unit
      cases eq : ts[i.val] <;> simp [terminalDiagonals,eq] at h
      subst d
      norm_num
    · obtain ⟨p,_,h⟩ := List.mem_flatMap.mp glue
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> norm_num
  have exactD : ds.length ≤ ts.length+2*(syncKeys ts).length := (unit_model_sizes ts).1
  have s : (syncKeys ts).length ≤ 2*ts.length*(width (2*ts.length)-1)+(2*ts.length)*(2*ts.length) := by
    simpa only [syncKeys,List.length_map] using events_length_bound (termLabel ts)
  have terms : ts.length = magnitude m := unit_terms_length m
  rw [terms] at s exactD
  have val := constant_charge_bound ds small
  have sub := Int.natAbs_add_le (constant ds) (-1)
  change (constant ds - 1).natAbs ≤ _
  rw [sub_eq_add_neg]
  change (constant ds + -1).natAbs ≤ _
  have one : (-1 : Int).natAbs = 1 := rfl
  rw [one] at sub
  omega

#print axioms unit_frame_threshold_bound

#print axioms unit_terms_length
#print axioms events_length_bound
#print axioms unit_frame_size
#print axioms unit_frame_roster_bounded

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
