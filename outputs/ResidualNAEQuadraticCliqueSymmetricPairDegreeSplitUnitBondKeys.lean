import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitIncidence

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

set_option maxHeartbeats 1800000

def itemBonds (ts : List UnitTerm) : List Coupling :=
  (List.finRange ts.length).flatMap (terminalInteractions ts)

theorem terminal_index {n : Nat} (i : Fin n) : terminal i/width n = i.val :=
  address_div i (by unfold width; omega)

theorem terminal_slot {n : Nat} (i : Fin n) : terminal i%width n = i.val%2 :=
  address_mod i (by unfold width; omega)

theorem item_bond_view {ts : List UnitTerm} {b : Coupling} (used : b ∈ itemBonds ts) :
    ∃ (i : Fin ts.length) (u v : Nat) (negative : Bool),
      ts[i.val] = .product u v negative ∧
      b = ((terminal (port i false),terminal (port i true)),if negative then -1 else 1) := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp used
  cases value : ts[i.val] with
  | square v => simp [terminalInteractions,value] at h
  | product u v negative =>
    exact ⟨i,u,v,negative,value,by simpa [terminalInteractions,value] using h⟩

theorem wire_key_view {n : Nat} {p : Key} (used : p ∈ wireKeys n) :
    ∃ (i : Fin n) (slot : Nat), slot+1 < width n ∧ p = (address i slot,address i (slot+1)) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp used
  obtain ⟨slot,hs,rfl⟩ := List.mem_map.mp hi
  exact ⟨i,slot,by have := List.mem_range.mp hs; omega,rfl⟩

theorem contact_key_view {n : Nat} {label : Fin n → Nat} {p : Key} (used : p ∈ contactKeys label) :
    ∃ (i j : Fin n), i < j ∧ p = (address i (2*j.val+2),address j (2*i.val+3)) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp used
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact ⟨i,j,of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).1,rfl⟩

theorem item_bond_index_apart {ts : List UnitTerm} {b : Coupling} (used : b ∈ itemBonds ts) :
    b.1.1/width (2*ts.length) ≠ b.1.2/width (2*ts.length) := by
  obtain ⟨i,_,_,_,_,rfl⟩ := item_bond_view used
  simp only [terminal_index,port,Bool.false_eq_true,ite_false,ite_true]
  omega

theorem wire_index_same {n : Nat} {p : Key} (used : p ∈ wireKeys n) : p.1/width n = p.2/width n := by
  obtain ⟨i,j,room,rfl⟩ := wire_key_view used
  rw [address_div i (by omega : j < width n),address_div i room]

theorem contact_index_apart {n : Nat} {label : Fin n → Nat} {p : Key} (used : p ∈ contactKeys label) :
    p.1/width n ≠ p.2/width n := by
  obtain ⟨i,j,before,rfl⟩ := contact_key_view used
  rw [address_div i (left_room j),address_div j (right_room before)]
  exact Nat.ne_of_lt before

theorem contact_slots {n : Nat} {label : Fin n → Nat} {p : Key} (used : p ∈ contactKeys label) :
    2 ≤ p.1%width n ∧ 2 ≤ p.2%width n := by
  obtain ⟨i,j,before,rfl⟩ := contact_key_view used
  rw [address_mod i (left_room j),address_mod j (right_room before)]
  omega

private theorem item_bond_nodup (ts : List UnitTerm) : ((itemBonds ts).map Prod.fst).Nodup := by
  simp only [itemBonds,List.map_flatMap]
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => ?_,?_⟩
  · cases h : ts[i.val] <;> simp [terminalInteractions,h]
  · apply (List.nodup_finRange _).imp
    intro i j apart
    apply List.disjoint_left.mpr
    intro p hp hq
    cases hi : ts[i.val] <;> cases hj : ts[j.val] <;> simp [terminalInteractions,hi,hj] at hp hq
    have left := congrArg (fun z : Key => z.1 / width (2*ts.length)) (hp.symm.trans hq)
    simp only [terminal_index,port,Bool.false_eq_true,ite_false] at left
    exact apart (Fin.ext (by omega))

theorem unit_bond_keys_nodup (ts : List UnitTerm) : ((unitModel ts).2.map Prod.fst).Nodup := by
  have glue : (glueBonds 2 (syncKeys ts)).map Prod.fst = syncKeys ts := by simp [glueBonds,List.map_map,Function.comp_def]
  change ((itemBonds ts ++ glueBonds 2 (syncKeys ts)).map Prod.fst).Nodup
  rw [List.map_append,glue,sync_keys_append]
  refine List.nodup_append.mpr ⟨item_bond_nodup ts,?_,?_⟩
  · refine List.nodup_append.mpr ⟨List.Nodup.of_map _ (wire_endpoints_nodup _ false),
      List.Nodup.of_map _ (contact_endpoints_nodup _ false),?_⟩
    intro p hp q hq eq
    exact contact_index_apart hq (eq ▸ wire_index_same hp)
  · intro p hp q hq eq
    subst q
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    rcases List.mem_append.mp hq with wire | contact
    · exact item_bond_index_apart hb (wire_index_same wire)
    · have lo := (contact_slots contact).1
      obtain ⟨i,_,_,_,_,rfl⟩ := item_bond_view hb
      rw [terminal_slot] at lo
      omega

theorem same_spine_wire {ts : List UnitTerm} {i : Fin (2*ts.length)} {slot : Nat} (room : slot+1 < width (2*ts.length)) :
    ((address i slot,address i (slot+1)),-4) ∈ (unitModel ts).2 := by
  have ws : (address i slot,address i (slot+1)) ∈ syncKeys ts :=
    List.mem_map.mpr ⟨SyncEvent.wire i slot,wire_mem (termLabel ts) i room,rfl⟩
  exact List.mem_append_right _ (List.mem_map_of_mem ws)

theorem bonds_split_view {ts : List UnitTerm} {b : Coupling} (used : b ∈ (unitModel ts).2) :
    b ∈ itemBonds ts ∨ (b.2 = -4 ∧ (b.1 ∈ wireKeys (2*ts.length) ∨ b.1 ∈ contactKeys (termLabel ts))) := by
  rcases List.mem_append.mp used with item | glue
  · exact .inl item
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp glue
    rw [sync_keys_append] at hp
    exact .inr ⟨rfl,List.mem_append.mp hp⟩

#print axioms unit_bond_keys_nodup
#print axioms same_spine_wire
#print axioms bonds_split_view

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
