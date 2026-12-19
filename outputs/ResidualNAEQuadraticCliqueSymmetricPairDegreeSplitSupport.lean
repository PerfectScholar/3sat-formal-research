import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitGraph
import ResidualNAEQuadraticCliqueDensePairsBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Iteration (Feasible evalInteger)
open DensePairs.SoftLock.PairBand (linkRows)
open ClassCounts

set_option maxHeartbeats 1450000

def zeroLayout : TwoSum.Layout := ([],(0,0,0))

def owners (p : Key) : Key := edge (p.1/2) (p.2/2)

private theorem edge_sym (u v : Nat) : edge u v = edge v u := by
  unfold edge
  split <;> split <;> simp_all <;> omega

theorem owners_edge (x y : Nat) : owners (edge x y) = edge (x/2) (y/2) := by
  unfold owners edge
  split
  · rfl
  · exact edge_sym ..

private theorem owners_pair (u v : Nat) (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    owners (edge (2*u+a) (2*v+b)) = edge u v := by
  rw [owners_edge,show (2*u+a)/2 = u by omega,show (2*v+b)/2 = v by omega]

theorem lock_owners (d : Nat × Int) : owners (lockRow d).1 = edge d.1 d.1 := by
  exact owners_pair d.1 d.1 0 1 (by decide) (by decide)

theorem link_owners {r e : Coupling} (h : r ∈ bondRows e) :
    owners r.1 = edge e.1.1 e.1.2 := by
  simp only [bondRows,linkRows,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact owners_pair e.1.1 e.1.2 0 0 (by decide) (by decide)
  · exact owners_pair e.1.1 e.1.2 0 1 (by decide) (by decide)
  · exact owners_pair e.1.1 e.1.2 1 0 (by decide) (by decide)
  · exact owners_pair e.1.1 e.1.2 1 1 (by decide) (by decide)

theorem lookup_contact {m : Model} {u v a b : Nat} (different : u ≠ v) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : TwoClasses.lookupWeight (compile m) (2*u+a) (2*v+b) ≠ 0) : Touch m.2 u v := by
  have row := DensePairs.lookup_present h
  rcases List.mem_append.mp row with unit | linked
  · obtain ⟨d,_,eq⟩ := List.mem_map.mp unit
    have same := congrArg (fun e : Coupling => owners e.1) eq
    change owners (lockRow d).1 = owners (edge (2*u+a) (2*v+b)) at same
    rw [lock_owners,owners_pair u v a b ha hb] at same
    exact (edge_orientation same).elim (fun h => (different (h.1.symm.trans h.2)).elim)
      (fun h => (different (h.2.symm.trans h.1)).elim)
  · obtain ⟨d,hd,has⟩ := List.mem_flatMap.mp linked
    have eq := link_owners has
    change owners (edge (2*u+a) (2*v+b)) = _ at eq
    exact ⟨d,hd,(owners_pair u v a b ha hb).symm.trans eq⟩

theorem bias_contact {m : Model} {u v : Nat} (different : u ≠ v)
    (h : bias (compile m) (pairOf u) (pairOf v) ≠ 0) : Touch m.2 u v := by
  by_cases left : parallel (compile m) (pairOf u) (pairOf v) = 0
  · have right : crossed (compile m) (pairOf u) (pairOf v) ≠ 0 := fun eq => h (by simp only [bias,left,eq,sub_self])
    exact lookup_contact different (show 0 ≤ 1 by decide) (show 1 ≤ 1 by decide) right
  · exact lookup_contact different (show 0 ≤ 1 by decide) (show 0 ≤ 1 by decide) left

def BipartiteBias (q : Energy × List Key) : Prop :=
  ∀ p ∈ q.2, ∀ r ∈ q.2, r ≠ p → bias q.1.2 p r ≠ 0 → p.1/2%2 ≠ r.1/2%2

def SparseFrame (q : Energy × List Key) : Prop :=
  PureDifferenceFrame q ∧ TwoSum.Sparse.BoundedDegree 3 q.1.2 q.2 zeroLayout ∧ BipartiteBias q

theorem output_subcubic (m : Model) : TwoSum.Sparse.BoundedDegree 3 (output m).1.2 (output m).2 zeroLayout := by
  intro p hp
  have nd : (keys m).Nodup := roster_nodup (endpoint_unique m)
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨z,allowed⟩ := contact_three m u
  let candidates : List Key := [pairOf (u-1),pairOf (u+1),pairOf z]
  apply ((nd.filter _).length_le_of_subset (l₂ := candidates) ?_).trans (by decide : 3 ≤ 3)
  intro q hq
  obtain ⟨source,apart,diff⟩ := TwoSum.Sparse.neighbour_mem.mp hq
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp source
  have ne : u ≠ v := fun eq => apart (by rw [eq])
  have nonzero : bias (compile (split m)) (pairOf u) (pairOf v) ≠ 0 := diff
  change pairOf v ∈ ([u-1,u+1,z] : List Nat).map pairOf
  exact List.mem_map_of_mem (allowed v (bias_contact ne nonzero))

theorem output_bipartite (m : Model) : BipartiteBias (output m) := by
  intro p hp q hq ne nonzero
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
  have distinct : u ≠ v := fun eq => ne (by rw [eq])
  have parity := contact_bipartite (bias_contact distinct nonzero)
  change (2*u)/2%2 ≠ (2*v)/2%2
  omega

theorem fromPartition_positive (xs : List Nat) : ∀ d ∈ (fromPartition xs).1, 0 < d.2 := by
  intro d h
  rcases List.mem_cons.mp h with anchor | rest
  · subst d
    have len : (items xs).length = xs.length+2 := by simp [items,indexed,Nat.add_assoc]
    change 0 < ((items xs).length : Int)-1
    omega
  · obtain ⟨p,_,choices⟩ := List.mem_flatMap.mp rest
    simp only [unaryItems,List.mem_cons,List.mem_nil_iff,or_false] at choices
    rcases choices with rfl | rfl | rfl
    · change 0 < (p.2 : Int)^2+1
      positivity
    · change 0 < (2 : Int); decide
    · change 0 < (2 : Int); decide

theorem partition_output_sparse (xs : List Nat) : SparseFrame (output (fromPartition xs)) :=
  ⟨output_pure (fromPartition_positive xs),output_subcubic (fromPartition xs),output_bipartite (fromPartition xs)⟩

private theorem energy_zero (m : Model) : energy m (fun _ => 0) = 0 := by
  have units : unary (fun _ => 0) = fun _ => 0 := funext (fun d => by simp [unary])
  have bonds : bond (fun _ => 0) = fun _ => 0 := funext (fun r => by simp [bond])
  simp [energy,units,bonds]

private theorem equal_cost {m : Model} (positive : ∀ d ∈ m.1, 0 < d.2) (a : Nat → Bool)
    (same : ∀ p ∈ keys m, a p.1 = a p.2) : evalInteger (compile (split m)) a = constant (split m).1 := by
  obtain ⟨_,ds,bs,terms,namesD,namesB⟩ := output_pure positive
  have sameTwo : compile (split m) = compile (ds,bs) := terms
  have paid' : evalInteger (compile (ds,bs)) a = constant ds := by
    have off (i : Nat) (hp : pairOf i ∈ keys m) : induced a i = 0 := by
      unfold induced difference
      rw [same _ hp,sub_self]
    have diag : (ds.map (unary (induced a))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hx
      simp [unary,off d.1 (namesD d mem).1]
    have links : (bs.map (bond (induced a))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hx
      simp [bond,off r.1.1 (namesB r mem).1]
    rw [compile_cost]
    change constant ds+4*((ds.map _).sum+(bs.map _).sum) = constant ds
    rw [diag,links]
    ring
  have constantEq : constant (split m).1 = constant ds := by
    have off : induced (fun _ => false) = fun _ => 0 := by funext p; rfl
    have sameEval := congrArg (fun es => evalInteger es (fun _ => false)) sameTwo
    simpa only [compile_cost,off,energy_zero,Prod.fst,mul_zero,add_zero] using sameEval
  rw [sameTwo,paid',constantEq]

theorem output_sound_iff {m : Model} (positive : ∀ d ∈ m.1, 0 < d.2) :
    SoundContraction (output m) ↔ ¬Feasible (output m).1 := by
  have affine := negative_iff_feasible (split m)
  constructor
  · rintro contracts sat
    obtain ⟨s,valid,low⟩ := affine.mp sat
    obtain ⟨b,same,le⟩ := contracts (encodeSpins s)
    change evalInteger (compile (split m)) b ≤ evalInteger (compile (split m)) (encodeSpins s) at le
    rw [equal_cost positive b same,compile_cost,induced_encode s valid] at le
    omega
  · intro no a
    have valid := induced_valid a
    have low : 0 ≤ energy (split m) (induced a) := le_of_not_gt (fun h => no (affine.mpr ⟨_,valid,h⟩))
    refine ⟨fun _ => false,fun _ _ => rfl,?_⟩
    change evalInteger (compile (split m)) (fun _ => false) ≤ evalInteger (compile (split m)) a
    rw [equal_cost positive _ (fun _ _ => rfl),compile_cost]
    omega

theorem output_partition (xs : List Nat) : Feasible (output (fromPartition xs)).1 ↔ xs ∈ Cslib.Complexity.Partition :=
  (output_exact _).trans (partition_iff_negative xs).symm

theorem output_fixed_threshold_iff {m : Model} (positive : ∀ d ∈ m.1, 0 < d.2) :
    PreservesThreshold (output m) ↔ ¬Feasible (output m).1 := by
  have impossible : ¬∃ b : Nat → Bool, (∀ p ∈ (output m).2, b p.1 = b p.2) ∧
      evalInteger (output m).1.2 b ≤ (output m).1.1 := by
    rintro ⟨b,same,low⟩
    change evalInteger (compile (split m)) b ≤ constant (split m).1-1 at low
    rw [equal_cost positive b same] at low
    omega
  unfold PreservesThreshold
  rw [iff_false_intro impossible,iff_false]

#print axioms bias_contact
#print axioms output_subcubic
#print axioms output_bipartite
#print axioms partition_output_sparse
#print axioms output_sound_iff
#print axioms output_partition
#print axioms output_fixed_threshold_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
