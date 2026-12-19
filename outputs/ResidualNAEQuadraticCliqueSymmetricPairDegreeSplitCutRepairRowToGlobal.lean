import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairFixedDemandNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand

set_option maxHeartbeats 2500000

def RowReady (q : Network) : Prop := ∀ d ∈ q.1, d.1 ≠ 0 ∧ d.2 = 1

def doubleWire (w : Key × Nat) : Key × Nat := ((2*w.1.1,2*w.1.2),w.2)

def scaledLeaf (b : Nat) (d : Nat × Nat) : Nat × Nat := (2*d.1,b)

def twinWires (b : Nat) (d : Nat × Nat) : Wires :=
  [((0,2*d.1),b),((1,2*d.1),b)]

def weightedRowGlobal (b k : Nat) (q : Network) : Network :=
  ((0,b*(k+1))::(1,b*(q.1.length-k+1))::q.1.map (scaledLeaf b),
    q.2.map doubleWire ++ q.1.flatMap (twinWires b))

theorem ready_free (q : Network) (h : RowReady q) : freeDemands q [0] = q.1 := by
  apply List.filter_eq_self.mpr
  intro d hd
  have away := (h d hd).1
  simp [away]

theorem unit_mass_total (ds : Demands) (units : ∀ d ∈ ds, d.2 = 1) :
    mass ds (fun _ => true) = ds.length := by
  unfold mass
  have eq : (ds.map fun d => if true then d.2 else 0) = ds.map (fun _ => 1) := by
    apply List.map_congr_left
    intro d hd
    exact units d hd
  rw [eq,List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_one]

private theorem scaled_leaf_mass (q : Network) (ready : RowReady q) (b : Nat) (s : Nat → Bool) :
    mass (q.1.map (scaledLeaf b)) s = b*mass q.1 (fun v => s (2*v)) := by
  unfold mass
  rw [List.map_map,← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro d hd
  have one := (ready d hd).2
  cases a : s (2*d.1) <;> simp [scaledLeaf,a,one]

theorem weighted_row_mass (q : Network) (ready : RowReady q) (b k : Nat) (s : Nat → Bool) :
    mass (weightedRowGlobal b k q).1 s =
      (if s 0 then b*(k+1) else 0)+(if s 1 then b*(q.1.length-k+1) else 0)+
        b*mass q.1 (fun v => s (2*v)) := by
  change (if s 0 then b*(k+1) else 0)+((if s 1 then b*(q.1.length-k+1) else 0)+
    mass (q.1.map (scaledLeaf b)) s) = _
  rw [scaled_leaf_mass q ready b]
  omega

private theorem twin_cost (ds : Demands) (unit : ∀ d ∈ ds, d.2 = 1) (b : Nat) (s : Nat → Bool)
    (zero : s 0 = false) :
    capacity (ds.flatMap (twinWires b)) s =
      if s 1 then b*ds.length else 2*b*mass ds (fun v => s (2*v)) := by
  induction ds with
  | nil => simp [capacity,mass]
  | cons d ds ih =>
    have tail := ih (fun d hd => unit d (List.mem_cons_of_mem _ hd))
    have one := unit d List.mem_cons_self
    rw [List.flatMap_cons,capacity_append,tail]
    cases h : s 1 <;> cases p : s (2*d.1) <;>
      simp [h,p,zero,twinWires,capacity,mass,one,Nat.mul_add,Nat.mul_assoc] <;> omega

theorem weighted_row_capacity (q : Network) (ready : RowReady q) (b k : Nat) (s : Nat → Bool)
    (zero : s 0 = false) :
    capacity (weightedRowGlobal b k q).2 s = capacity q.2 (fun v => s (2*v))+
      if s 1 then b*q.1.length else 2*b*mass q.1 (fun v => s (2*v)) := by
  simp only [weightedRowGlobal,capacity_append,twin_cost q.1 (fun d hd => (ready d hd).2) b s zero]
  simp only [capacity,List.map_map,Function.comp_def,doubleWire]
  rfl

theorem weighted_row_opposite (q : Network) (ready : RowReady q) (k t : Nat) (room : k ≤ q.1.length)
    (s : Nat → Bool) (zero : s 0 = false) (one : s 1 = true) :
    violates (weightedRowGlobal (t+1) k q) s ↔
      mass q.1 (fun v => s (2*v)) = k ∧ capacity q.2 (fun v => s (2*v)) ≤ t := by
  let n := q.1.length
  let m := mass q.1 (fun v => s (2*v))
  let b := t+1
  let c := capacity q.2 (fun v => s (2*v))
  have total := mass_complement q.1 (fun v => s (2*v))
  rw [unit_mass_total q.1 (fun d hd => (ready d hd).2)] at total
  have bound : m ≤ n := by dsimp [m,n]; omega
  have comp : mass q.1 (fun v => !s (2*v)) = n-m := by dsimp [m,n]; omega
  rw [violates,weighted_row_capacity q ready _ _ s zero,weighted_row_mass q ready,weighted_row_mass q ready]
  simp only [zero,one,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true,zero_add,add_zero,comp]
  change c+b*n < min (b*(n-k+1)+b*m) (b*(k+1)+b*(n-m)) ↔ m = k ∧ c ≤ t
  rw [← Nat.mul_add,← Nat.mul_add,lt_min_iff]
  have positive : 0 < b := Nat.succ_pos _
  constructor
  · rintro ⟨lo,hi⟩
    have a : n < n-k+1+m := by
      by_contra h
      have le : n-k+1+m ≤ n := Nat.le_of_not_gt h
      have limit := Nat.mul_le_mul_left b le
      omega
    have z : n < k+1+(n-m) := by
      by_contra h
      have le : k+1+(n-m) ≤ n := Nat.le_of_not_gt h
      have limit := Nat.mul_le_mul_left b le
      omega
    have same : m = k := by dsimp [n] at *; omega
    refine ⟨same,?_⟩
    rw [same,show n-k+1+k = n+1 by omega,Nat.mul_add,Nat.mul_one] at lo
    dsimp [b] at lo
    omega
  · rintro ⟨rfl,cheap⟩
    have same₁ : n-m+1+m = n+1 := by omega
    have same₂ : m+1+(n-m) = n+1 := by omega
    rw [same₁,same₂,Nat.mul_add,Nat.mul_one]
    dsimp [b]
    omega

theorem weighted_row_same (q : Network) (ready : RowReady q) (b k : Nat) (s : Nat → Bool)
    (zero : s 0 = false) (one : s 1 = false) : ¬ violates (weightedRowGlobal b k q) s := by
  rw [violates,weighted_row_capacity q ready _ _ s zero,weighted_row_mass q ready]
  simp only [zero,one,Bool.false_eq_true,ite_false,zero_add]
  intro bad
  have le : b*mass q.1 (fun v => s (2*v)) ≤ 2*b*mass q.1 (fun v => s (2*v)) := by
    rw [Nat.mul_assoc,two_mul]; omega
  have small := (lt_min_iff.mp bad).1
  omega

theorem weighted_row_global_exact (q : Network) (ready : RowReady q) (k t : Nat) (room : k ≤ q.1.length) :
    (∃ c ≤ t, AttainsCost q [0] (fun _ => false) k c) ↔
      ∃ s : Nat → Bool, violates (weightedRowGlobal (t+1) k q) s := by
  constructor
  · rintro ⟨c,cheap,s,face,load,cap⟩
    rw [ready_free q ready] at load
    have pin : s 0 = false := face 0 (by simp)
    let out (v : Nat) := if v = 1 then true else s (v/2)
    have zero : out 0 = false := pin
    have one : out 1 = true := rfl
    have agree : (fun v => out (2*v)) = s := by
      funext v
      simp [out,Nat.mul_comm 2 v]
    refine ⟨out,(weighted_row_opposite q ready k t room out zero one).mpr ?_⟩
    rw [agree,load,cap]
    exact ⟨rfl,cheap⟩
  · rintro ⟨s,bad⟩
    have pinned (s : Nat → Bool) (zero : s 0 = false) (bad : violates (weightedRowGlobal (t+1) k q) s) :
        ∃ c ≤ t, AttainsCost q [0] (fun _ => false) k c := by
      cases right : s 1
      · exact False.elim (weighted_row_same q ready _ _ s zero right bad)
      · obtain ⟨load,cheap⟩ := (weighted_row_opposite q ready k t room s zero right).mp bad
        refine ⟨_,cheap,(fun v => s (2*v)),?_,?_,rfl⟩
        · intro v hv
          rw [List.mem_singleton.mp hv]
          exact zero
        · rwa [ready_free q ready]
    cases zero : s 0
    · exact pinned s zero bad
    · exact pinned (fun v => !s v) (by simp [zero]) ((violates_complement _ s).mpr bad)

#print axioms weighted_row_opposite
#print axioms weighted_row_same
#print axioms weighted_row_global_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.FixedDemand
