import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitPriceGeometry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open DensePairs.SoftLock.PairBand (linkRows)

set_option maxHeartbeats 950000

private theorem lock_sum_nonpos (ds : Charges) (positive : ∀ d ∈ ds, 0 ≤ d.2) (key : Key) :
    summedWeight (ds.map lockRow) key ≤ 0 := by
  induction ds with
  | nil => exact le_rfl
  | cons d rest ih =>
    have tail := ih (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    have sign := positive d List.mem_cons_self
    have val : (lockRow d).2 = -2*d.2 := rfl
    by_cases name : (lockRow d).1 = key
    · simp only [summedWeight,List.map_cons,List.filter_cons,name,beq_self_eq_true,ite_true,List.sum_cons,val] at tail ⊢
      omega
    · simpa only [summedWeight,List.map_cons,List.filter_cons,beq_eq_false_iff_ne.mpr name,Bool.false_eq_true,ite_false] using tail

theorem normalized_pair_price_bound {m : Model} (positive : ∀ d ∈ m.1, 0 ≤ d.2) {r : Coupling}
    (hr : r ∈ (Budget.normalize (output m).1).2) (same : r.1.1/2 = r.1.2/2) : r.2 ≤ -2*strength m := by
  obtain ⟨u,inside,key⟩ := List.mem_map.mp (normalized_pair_key hr same)
  obtain ⟨v,home,spots⟩ := List.mem_flatMap.mp inside
  obtain ⟨i,slot,rfl⟩ := List.mem_map.mp spots
  have within := List.mem_range.mp slot
  have reweight := ((normalize_row_iff (e := (output m).1) (compile_row_sorted m) _ _).mp hr).2.2
  rw [← key,split_lock_coefficient home within] at reweight
  have source := lock_sum_nonpos (lifted m).1 (fun d hd => by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hd
    exact positive q hq) (pairOf (atCopy m v i))
  have width : 2 ≤ span m := by unfold span; omega
  have sign : 0 < strength m := by unfold strength; omega
  split at reweight <;> split at reweight <;> split at reweight <;> omega

private theorem moved_indices_room {m : Model} {r : Coupling × Nat} (hr : r ∈ m.2.zipIdx) :
    (movedBond m r).1.1 % span m+1 < span m ∧ (movedBond m r).1.2 % span m+1 < span m := by
  have index := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hr)).1
  obtain ⟨_,_,lo,hi⟩ := port_slots hr
  have x : atCopy m r.1.1.1 (2*r.2)%span m+1 < span m := by rw [copy_mod lo]; unfold span; omega
  have y : atCopy m r.1.1.2 (2*r.2+1)%span m+1 < span m := by rw [copy_mod hi]; unfold span; omega
  unfold movedBond edge
  split
  · exact ⟨x,y⟩
  · exact ⟨y,x⟩

theorem light_price_moved_pair {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    (positive : ∀ d ∈ m.1, 0 ≤ d.2) {w : Int} (over : -2*strength m < w) (negative : w < 0)
    {p : Key} (hp : p ∈ matching (Budget.normalize (output m).1).2 w) :
    Touch (lifted m).2 (p.1/2) (p.2/2) ∧
      (p.1/2)/span m ≠ (p.2/2)/span m ∧
      (p.1/2)%span m+1 < span m ∧ (p.2/2)%span m+1 < span m := by
  have hr := mem_matching.mp hp
  have separate : p.1/2 ≠ p.2/2 := fun same => (Int.not_lt_of_ge (normalized_pair_price_bound positive hr same)) over
  have link := ((normalized_cross_row proper (r := (p,w)) separate).mp hr).1
  obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp link
  have key : edge (p.1/2) (p.2/2) = edge b.1.1 b.1.2 := link_owners used
  rcases List.mem_append.mp hb with moved | wire
  · refine ⟨⟨b,moved,key⟩,?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp moved
    have distant := moved_away hr (proper _ (List.fst_mem_of_mem_zipIdx hr))
    have room := moved_indices_room hr
    rcases edge_orientation key with ⟨left,right⟩ | ⟨left,right⟩ <;> rw [left,right]
    · exact ⟨distant,room⟩
    · exact ⟨distant.symm,room.2,room.1⟩
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp wire
    simp only [bondRows,linkRows,List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with h | h | h | h <;>
      have eq := congrArg Prod.snd h <;> change w = _ at eq <;> simp only [uniformRow] at eq <;> unfold strength at * <;> omega

theorem moved_pair_named {m : Model} {u v : Nat} (linked : Touch (lifted m).2 u v) :
    u ∈ copyNames m ∧ v ∈ copyNames m := by
  obtain ⟨b,hb,key⟩ := linked
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
  have xy := moved_nodes hr
  rcases edge_orientation key with ⟨left,right⟩ | ⟨left,right⟩ <;> rw [left,right]
  · exact ⟨xy.1,xy.2.1⟩
  · exact ⟨xy.2.1,xy.1⟩

theorem no_third_cross_contact {m : Model} {u v z : Nat} (link : Touch (lifted m).2 u v)
    (apart : v ≠ z) (homes : u/span m ≠ z/span m) : ¬ Touch (split m).2 u z := by
  rintro ⟨b,hb,key⟩
  rcases List.mem_append.mp hb with moved | wire
  · exact apart (one_external link ⟨b,moved,key⟩)
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp wire
    have home := wire_home hw
    rcases edge_orientation key with ⟨left,right⟩ | ⟨left,right⟩ <;> rw [left,right] at homes
    · exact homes home
    · exact homes home.symm

#print axioms normalized_pair_price_bound
#print axioms light_price_moved_pair
#print axioms moved_pair_named
#print axioms no_third_cross_contact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
