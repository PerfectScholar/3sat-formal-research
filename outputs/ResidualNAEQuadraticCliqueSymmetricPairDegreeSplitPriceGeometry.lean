import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitNormalized

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open DensePairs.SoftLock.PairBand (linkRows endpoints)

set_option maxHeartbeats 2000000

private theorem pairOf_injective : Function.Injective pairOf := by
  intro a b same
  have eq := congrArg Prod.fst same
  change 2*a = 2*b at eq
  omega

private theorem ordered_pair (v : Nat) : (pairOf v).1 < (pairOf v).2 := by simp [pairOf]

private def sideAt (first : Bool) (p : Key) : Nat := if first then p.1 else p.2

private def sideRows (first : Bool) (k : Int) (ws : List Key) : List Coupling :=
  ws.map fun p => (pairOf (sideAt first p),-2*k)

private theorem sideRows_unique (m : Model) (first : Bool) :
    ((sideRows first (strength m) (wires m)).map Prod.fst).Nodup := by
  unfold sideRows
  rw [List.map_map]
  apply (List.nodup_map_iff_inj_on (wires_unique m)).mpr
  intro a ha b hb eq
  have sides : sideAt first a = sideAt first b := pairOf_injective eq
  have hopA := (wire_nodes ha).2.2
  have hopB := (wire_nodes hb).2.2
  apply Prod.ext <;> cases first <;> simp only [sideAt,Bool.false_eq_true,ite_false,ite_true] at sides <;> omega

private theorem glue_read (ws : List Key) (k : Int) (p : Key) :
    summedWeight ((glueCharges k ws).map lockRow) p =
      summedWeight (sideRows true k ws) p + summedWeight (sideRows false k ws) p := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change summedWeight (lockRow (w.1,k)::lockRow (w.2,k)::(glueCharges k ws).map lockRow) p =
      summedWeight ((pairOf w.1,-2*k)::sideRows true k ws) p +
      summedWeight ((pairOf w.2,-2*k)::sideRows false k ws) p
    have row (v : Nat) : lockRow (v,k) = (pairOf v,-2*k) := Prod.ext (lock_name _) rfl
    rw [row,row]
    by_cases a : pairOf w.1 = p <;> by_cases b : pairOf w.2 = p <;>
      simp only [summedWeight,List.filter_cons,beq_iff_eq,a,b,ite_true,ite_false,List.map_cons,List.sum_cons] at ih ⊢ <;>
      omega

private theorem wire_outgoing {m : Model} {v i : Nat} (hv : v ∈ vertices m) (hi : i < span m) :
    summedWeight (sideRows true (strength m) (wires m)) (pairOf (atCopy m v i)) =
      if i+1 < span m then -2*strength m else 0 := by
  by_cases next : i+1 < span m
  · rw [ite_eq_left next]
    exact summedWeight_unique (sideRows_unique m true) (List.mem_map_of_mem (wire_present hv next))
  · rw [ite_eq_right next]
    apply summedWeight_absent
    intro r hr eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨home,_,j,valid,head,_⟩ := wire_slots (show (p.1,p.2) ∈ wires m from hp)
    have same : p.1 = atCopy m v i := pairOf_injective eq
    have slot := congrArg (· % span m) (head.symm.trans same)
    change atCopy m home j % span m = atCopy m v i % span m at slot
    rw [copy_mod (by omega : j < span m),copy_mod hi] at slot
    omega

private theorem wire_incoming {m : Model} {v i : Nat} (hv : v ∈ vertices m) (hi : i < span m) :
    summedWeight (sideRows false (strength m) (wires m)) (pairOf (atCopy m v i)) =
      if 0 < i then -2*strength m else 0 := by
  by_cases prev : 0 < i
  · rw [ite_eq_left prev]
    have eq : i-1+1 = i := by omega
    have h : (atCopy m v (i-1),atCopy m v i) ∈ wires m := by
      simpa only [eq] using wire_present (i := i-1) hv (by omega)
    exact summedWeight_unique (sideRows_unique m false) (List.mem_map_of_mem h)
  · rw [ite_eq_right prev]
    apply summedWeight_absent
    intro r hr eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨home,_,j,valid,_,tail⟩ := wire_slots (show (p.1,p.2) ∈ wires m from hp)
    have same : p.2 = atCopy m v i := pairOf_injective eq
    have slot := congrArg (· % span m) (tail.symm.trans same)
    change atCopy m home (j+1) % span m = atCopy m v i % span m at slot
    rw [copy_mod valid,copy_mod hi] at slot
    omega

theorem split_lock_coefficient {m : Model} {v i : Nat} (hv : v ∈ vertices m) (hi : i < span m) :
    let key := pairOf (atCopy m v i)
    summedWeight (output m).1.2 key =
      (if i = 0 then summedWeight ((lifted m).1.map lockRow) key else 0) +
        ((if i+1 < span m then -2*strength m else 0)+(if 0 < i then -2*strength m else 0)) := by
  let u := atCopy m v i
  let k := strength m
  have source : summedWeight ((lifted m).1.map lockRow) (pairOf u) =
      if i = 0 then summedWeight ((lifted m).1.map lockRow) (pairOf u) else 0 := by
    split
    · rfl
    · rename_i off
      apply summedWeight_absent
      intro r hr eq
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      obtain ⟨original,_,rfl⟩ := List.mem_map.mp ha
      have names : atCopy m original.1 0 = u := pairOf_injective ((lock_name _).symm.trans eq)
      have slot := congrArg (· % span m) names
      change atCopy m original.1 0 % span m = atCopy m v i % span m at slot
      rw [copy_mod (span_pos m),copy_mod hi] at slot
      exact off slot.symm
  have noLink : ∀ r ∈ linkPart m, r.1 ≠ pairOf u := by
    intro r hr eq
    have h := link_owners_distinct hr
    rw [eq] at h
    change (2*u)/2 ≠ (2*u+1)/2 at h
    omega
  change summedWeight ((((lifted m).1++glueCharges k (wires m)).map lockRow)++linkPart m) (pairOf u) = _
  rw [List.map_append,summedWeight_append,summedWeight_append,summedWeight_absent noLink,add_zero,
    glue_read,wire_outgoing hv hi,wire_incoming hv hi]
  exact congrArg (· + _) source

theorem normalized_inner_lock {m : Model} {v i : Nat} (hv : v ∈ vertices m) (lo : 0 < i) (hi : i+1 < span m) :
    (pairOf (atCopy m v i),-4*strength m) ∈ (Budget.normalize (output m).1).2 := by
  apply (normalize_row_iff (compile_row_sorted m) _ _).mpr
  have pos : 0 < strength m := by unfold strength; omega
  refine ⟨ordered_pair _,by omega,?_⟩
  have coeff := split_lock_coefficient hv (by omega : i < span m)
  dsimp only at coeff
  rw [ite_eq_right lo.ne.symm,ite_eq_left hi,ite_eq_left lo] at coeff
  omega

private theorem link_row_bound {m : Model} {r : Coupling} (hr : r ∈ linkPart m) : r.2.natAbs ≤ 2*(magnitude m+1) := by
  obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp hr
  have bound : b.2.natAbs ≤ 2*(magnitude m+1) := by
    rcases List.mem_append.mp hb with moved | wire
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp moved
      have h := List.single_le_sum (fun n _ => Nat.zero_le n) p.1.2.natAbs
        (List.mem_map_of_mem (f := fun t : Coupling => t.2.natAbs) (List.fst_mem_of_mem_zipIdx hp))
      change p.1.2.natAbs ≤ 2*(magnitude m+1)
      unfold magnitude
      omega
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp wire
      change (-2*strength m).natAbs ≤ 2*(magnitude m+1)
      rw [show strength m = (↑(magnitude m+1) : Int) by simp [strength]]
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact le_rfl
  simp only [bondRows,linkRows,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> simpa only [uniformRow,Int.natAbs_neg] using bound

theorem normalized_pair_key {m : Model} {r : Coupling} (hr : r ∈ (Budget.normalize (output m).1).2)
    (same : r.1.1/2 = r.1.2/2) : r.1 ∈ keys m := by
  have eq := ((normalize_row_iff (e := (output m).1) (compile_row_sorted m) r.1 r.2).mp hr).2
  have source : ∃ e ∈ (output m).1.2, e.1 = r.1 := by
    by_contra absent
    exact eq.1 (eq.2.trans (summedWeight_absent (fun e he name => absent ⟨e,he,name⟩)))
  obtain ⟨e,he,name⟩ := source
  rcases List.mem_append.mp he with unary | linked
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp unary
    rw [← name,lock_name]
    apply List.mem_map_of_mem
    rcases List.mem_append.mp hd with inSource | inWire
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp inSource
      exact copy_named (node_of_unit hs) (span_pos m)
    · obtain ⟨p,hp,via⟩ := List.mem_flatMap.mp inWire
      obtain ⟨left,right,_⟩ := wire_nodes hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at via
      rcases via with rfl | rfl <;> assumption
  · exact (link_owners_distinct linked (by rwa [name])).elim

theorem heavy_price_roster_subset {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2)
    {w : Int} (heavy : w < -2*strength m) : matching (Budget.normalize (output m).1).2 w ⊆ keys m := by
  intro p hp
  have hr := mem_matching.mp hp
  apply normalized_pair_key hr
  by_contra apart
  have bnd := link_row_bound ((normalized_cross_row proper apart).mp hr).1
  have sign : 0 < strength m := by unfold strength; omega
  have eq := Int.eq_neg_natAbs_of_nonpos (by omega : w ≤ 0)
  change w.natAbs ≤ _ at bnd
  unfold strength at heavy
  omega

theorem highest_lock_roster_subset {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) :
    matching (Budget.normalize (output m).1).2 (-4*strength m) ⊆ keys m :=
  heavy_price_roster_subset proper (by unfold strength; omega)

theorem other_heavy_roster_at_starts {m : Model} (proper : ∀ b ∈ m.2, b.1.1 ≠ b.1.2) {w : Int}
    (heavy : w < -2*strength m) (other : w ≠ -4*strength m) :
    matching (Budget.normalize (output m).1).2 w ⊆ (vertices m).map (fun v => pairOf (atCopy m v 0)) := by
  intro p hp
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp (heavy_price_roster_subset proper heavy hp)
  obtain ⟨v,owner,data⟩ := List.mem_flatMap.mp inside
  obtain ⟨i,slot,rfl⟩ := List.mem_map.mp data
  have valid := List.mem_range.mp slot
  have val := ((normalize_row_iff (e := (output m).1) (compile_row_sorted m) _ _).mp (mem_matching.mp hp)).2.2
  have eq := split_lock_coefficient owner valid
  change w = summedWeight (output m).1.2 (pairOf (atCopy m v i)) at val
  rw [eq] at val
  have zero : i = 0 := by
    by_contra off
    have positive : 0 < i := Nat.pos_of_ne_zero off
    rw [ite_eq_right off,ite_eq_left positive,zero_add] at val
    split at val <;> omega
  exact List.mem_map.mpr ⟨v,owner,by rw [zero]⟩

#print axioms split_lock_coefficient
#print axioms normalized_inner_lock
#print axioms normalized_pair_key
#print axioms heavy_price_roster_subset
#print axioms highest_lock_roster_subset
#print axioms other_heavy_roster_at_starts

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
