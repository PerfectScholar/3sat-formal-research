import ResidualCyclicWindowException

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent adjacent_iff cycleProbe proposed)

set_option maxRecDepth 22500
set_option maxHeartbeats 7500000

private theorem coordinate_offset (q : Bag) {v : Nat} (used : v ∈ names q) :
    q.1 = v ∨ q.2.1 = v ∨ q.2.2.1 = v ∨ q.2.2.2 = v := by
  simpa only [names,List.mem_cons,List.not_mem_nil,or_false,eq_comm] using used

private theorem window_position {order : List Nat} {i v : Nat} (used : v ∈ names (bagAt order i)) :
    ∃ d ≤ 3, v = nameAt order (i+d) := by
  rcases coordinate_offset _ used with h | h | h | h
  · exact ⟨0,by decide,h.symm⟩
  · exact ⟨1,by decide,h.symm⟩
  · exact ⟨2,by decide,h.symm⟩
  · exact ⟨3,by decide,h.symm⟩

theorem valid_neighbor_bound {f : Formula} {order : List Nat} (ready : valid f order = true)
    {u : Nat} {xs : List Nat} (unique : xs.Nodup) (near : ∀ v ∈ xs, adjacent f u v = true) :
    xs.length ≤ 6 := by
  obtain ⟨span,covered⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨size,clean⟩ := Bool.and_eq_true_iff.mp span
  have width : 4 ≤ order.length := of_decide_eq_true size
  have nd : order.Nodup := List.dedup_eq_self.mp (beq_iff_eq.mp clean)
  let n := order.length
  let offsets := [0,1,2,4,5,6]
  let pool := offsets.map (fun d => nameAt order (order.idxOf u+n-3+d))
  have subset : xs ⊆ pool := by
    intro v used
    obtain ⟨different,r,hr,⟨b,hb⟩,⟨c,hc⟩⟩ := adjacent_iff.mp (near v used)
    obtain ⟨q,hq,inRow⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered r hr)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    have atU : u ∈ names (bagAt order i) := List.contains_iff_mem.mp (List.all_eq_true.mp inRow (u,b) hb)
    have atV : v ∈ names (bagAt order i) := List.contains_iff_mem.mp (List.all_eq_true.mp inRow (v,c) hc)
    obtain ⟨s,hs,start⟩ := window_position atU
    obtain ⟨t,ht,finish⟩ := window_position atV
    have unequal : s ≠ t := fun eq => different (start.trans (eq ▸ finish.symm))
    let d := 3+t-s
    have inside : d ∈ offsets := by
      simp only [offsets,List.mem_cons,List.not_mem_nil,or_false]
      dsimp [d]
      omega
    have live : (i+s)%n < n := Nat.mod_lt _ (by dsimp [n]; omega)
    have indexed : order.idxOf u = (i+s)%n := by
      rw [start,nameAt,List.getD_eq_getElem _ _ live,nd.idxOf_getElem]
    have shift : order.idxOf u ≡ i+s [MOD n] := by
      simp only [Nat.ModEq,indexed,Nat.mod_mod]
    have sum : order.idxOf u+n-3+d+s = order.idxOf u+n+t := by
      dsimp [d,n]
      omega
    have joined : (order.idxOf u+n-3+d)+s ≡ (i+t)+s [MOD n] := by
      rw [sum]
      calc
        _ ≡ (i+s)+n+t [MOD n] := (shift.add_right n).add_right t
        _ = (i+t)+s+n := by omega
        _ ≡ (i+t)+s [MOD n] := by simp [Nat.ModEq,Nat.add_mod_right]
    have eq := Nat.ModEq.add_right_cancel' s joined
    exact List.mem_map.mpr ⟨d,inside,by
      rw [finish]
      exact congrArg (fun j => order.getD j 0) eq⟩
  simpa only [pool,offsets,List.length_map,List.length_cons,List.length_nil] using unique.length_le_of_subset subset

theorem cycleProbe_many_neighbors {f : Formula} {u : Nat} {xs : List Nat}
    (large : 6 < xs.length) (unique : xs.Nodup) (near : ∀ v ∈ xs, adjacent f u v = true) :
    cycleProbe f = none := by
  cases result : cycleProbe f with
  | none => rfl
  | some b =>
    obtain ⟨order,_,verdict⟩ := first_some result
    unfold inspect at verdict
    split at verdict
    · rename_i ready
      exact False.elim ((Nat.not_le_of_lt large) (valid_neighbor_bound ready unique near))
    · cases verdict

#print axioms valid_neighbor_bound
#print axioms cycleProbe_many_neighbors

end CanonicalResidual.SettledCutBarriers.CyclicWindow
