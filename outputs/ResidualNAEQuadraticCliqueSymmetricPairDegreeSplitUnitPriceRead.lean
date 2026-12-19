import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitBondKeys
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitNormalized

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

open ClassCounts
open DensePairs.SoftLock.PairBand (linkRows)

set_option maxHeartbeats 1900000

def spineEnergy (ts : List UnitTerm) : Energy :=
  (constant (unitModel ts).1-1, compile (unitModel ts))

def spineRows (ts : List UnitTerm) : List Coupling := (Budget.normalize (spineEnergy ts)).2

theorem spine_rows_sorted (ts : List UnitTerm) :
    ∀ r ∈ (spineEnergy ts).2, r.1.1 < r.1.2 :=
  ordered_compile_rows (fun _ => unit_interaction_sorted)

theorem spine_cross_row {ts : List UnitTerm} {r : Coupling} (cross : r.1.1/2 ≠ r.1.2/2) :
    r ∈ spineRows ts ↔ r ∈ (unitModel ts).2.flatMap bondRows ∧ r.2 ≠ 0 :=
  normalized_compile_cross_row _ (fun _ => unit_interaction_sorted) (unit_bond_keys_nodup ts) cross

theorem edge_pair_slots {u v a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    owners (edge (2*u+a) (2*v+b)) = edge u v := by
  rw [owners_edge,show (2*u+a)/2 = u by omega,show (2*v+b)/2 = v by omega]

theorem spine_lookup_zero {ts : List UnitTerm} {u v a b : Nat} (apart : u ≠ v)
    (ha : a ≤ 1) (hb : b ≤ 1) (missing : ¬ Touch (unitModel ts).2 u v) :
    TwoClasses.lookupWeight (spineRows ts) (2*u+a) (2*v+b) = 0 := by
  by_contra found
  have row := DensePairs.lookup_present found
  have different : (edge (2*u+a) (2*v+b)).1/2 ≠ (edge (2*u+a) (2*v+b)).2/2 := by
    unfold edge
    split <;> dsimp only <;> omega
  rcases List.mem_flatMap.mp ((spine_cross_row different).mp row).1 with ⟨d,hd,seen⟩
  have same := link_owners seen
  rw [edge_pair_slots ha hb] at same
  exact missing ⟨d,hd,same⟩

theorem spine_lookup_row {ts : List UnitTerm} {u v : Nat} {w : Int}
    (row : (edge u v,w) ∈ spineRows ts) : TwoClasses.lookupWeight (spineRows ts) u v = w := by
  let es := spineRows ts
  have unique : (es.map Prod.fst).Nodup := (Fixed.normalize_canonical (spineEnergy ts)).1
  rw [lookup_eq_summed unique]
  exact summedWeight_unique unique row

theorem spine_wire_raw {ts : List UnitTerm} {i : Fin (2*ts.length)} {slot : Nat}
    (room : slot+1 < width (2*ts.length)) (a b : Bool) :
    ((2*address i slot+(if a then 1 else 0),2*address i (slot+1)+(if b then 1 else 0)),
      if a = b then (-4 : Int) else 4) ∈ spineRows ts := by
  have used := same_spine_wire (i := i) room
  have increasing : address i slot < address i (slot+1) := by unfold address; omega
  have names (x y : Nat) (h : x < y) : edge x y = (x,y) := ite_eq_left h.le
  apply (spine_cross_row (by cases a <;> cases b <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> omega)).mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,used,?_⟩,?_⟩
  · cases a <;> cases b <;>
      simp [bondRows,linkRows,uniformRow,pairOf,
        names _ _ (by omega : 2*address i slot < 2*address i (slot+1)),
        names _ _ (by omega : 2*address i slot < 2*address i (slot+1)+1),
        names _ _ (by omega : 2*address i slot+1 < 2*address i (slot+1)),
        names _ _ (by omega : 2*address i slot+1 < 2*address i (slot+1)+1)]
  · cases a <;> cases b <;> norm_num

theorem cross_price_view {ts : List UnitTerm} {r : Coupling} (used : r ∈ spineRows ts)
    (cross : r.1.1/2 ≠ r.1.2/2) (negative : r.2 < 0) :
    r.2 = -4 ∨ (r.2 = -1 ∧ ∃ b ∈ itemBonds ts, r ∈ bondRows b) := by
  obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp ((spine_cross_row cross).mp used).1
  have values : r.2 = b.2 ∨ r.2 = -b.2 := by
    simp only [bondRows,linkRows,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [uniformRow]
  rcases bonds_split_view hb with item | sync
  · have one : b.2 = 1 ∨ b.2 = -1 := by
      obtain ⟨i,u,v,sign,h,rfl⟩ := item_bond_view item
      cases sign <;> simp
    exact .inr ⟨by omega,⟨b,item,hr⟩⟩
  · have four := sync.1
    exact .inl (by omega)

def chargeAt (ds : Charges) (u : Nat) : Int := ((ds.filter fun d => d.1 == u).map Prod.snd).sum

private theorem lock_summed (ds : Charges) (u : Nat) :
    summedWeight (ds.map lockRow) (pairOf u) = -2*chargeAt ds u := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have inj : (pairOf d.1 == pairOf u) = (d.1 == u) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h
        have eq := congrArg Prod.fst h
        change 2*d.1 = 2*u at eq
        omega
      · intro h
        rw [h]
    have tail : (((List.map lockRow ds).filter fun r => r.1 == pairOf u).map Prod.snd).sum =
        -2*chargeAt ds u := ih
    simp only [summedWeight,List.map_cons,List.filter_cons,lock_name,inj,chargeAt]
    cases h : (d.1 == u)
    · simpa only [Bool.false_eq_true,ite_false,chargeAt] using tail
    · simp only [ite_true,List.map_cons,List.sum_cons,uniformRow,lockRow,tail,chargeAt]; ring

theorem spine_lock_weight (ts : List UnitTerm) (u : Nat) :
    summedWeight (spineEnergy ts).2 (pairOf u) = -2*chargeAt (unitModel ts).1 u := by
  have noLinks : ∀ r ∈ (unitModel ts).2.flatMap bondRows, r.1 ≠ pairOf u := by
    intro r hr eq
    obtain ⟨b,hb,read⟩ := List.mem_flatMap.mp hr
    have different := (unit_interaction_sorted hb).ne
    have same := link_owners read
    rw [eq,← lock_name (u,0),lock_owners] at same
    exact different ((edge_orientation same).elim (fun h => h.1.symm.trans h.2) (fun h => h.2.symm.trans h.1))
  change summedWeight (((unitModel ts).1.map lockRow) ++ (unitModel ts).2.flatMap bondRows) _ = _
  rw [summedWeight_append,summedWeight_absent noLinks,add_zero,lock_summed]

theorem spine_internal_view {ts : List UnitTerm} {r : Coupling} (used : r ∈ spineRows ts)
    (within : r.1.1/2 = r.1.2/2) :
    r.1 = pairOf (r.1.1/2) ∧ r.2 = -2*chargeAt (unitModel ts).1 (r.1.1/2) := by
  obtain ⟨ordered,_,read⟩ := (normalize_row_iff (spine_rows_sorted ts) r.1 r.2).mp used
  have which : r.1 = pairOf (r.1.1/2) := by
    apply Prod.ext <;> simp only [pairOf] <;> omega
  exact ⟨which,read.trans ((congrArg (summedWeight (spineEnergy ts).2) which).trans
    (spine_lock_weight ts (r.1.1/2)))⟩

theorem minus_one_cross {ts : List UnitTerm} {p : Key} (used : (p,(-1 : Int)) ∈ spineRows ts) :
    p.1/2 ≠ p.2/2 := by
  intro within
  have eq := (spine_internal_view used within).2
  change -1 = -2*chargeAt (unitModel ts).1 (p.1/2) at eq
  omega

#print axioms spine_cross_row
#print axioms spine_wire_raw
#print axioms cross_price_view
#print axioms spine_internal_view
#print axioms minus_one_cross

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
