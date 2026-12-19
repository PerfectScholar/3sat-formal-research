import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitNative
import ResidualNAEQuadraticTwoSumForestSparseBarrier
import ResidualNAEQuadraticTwoSumForestDiscover

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Cslib.Complexity
open Iteration (Feasible)
open ClassCounts

set_option maxHeartbeats 9800000
set_option maxRecDepth 19000

private def tiny : Model := ([(0,1),(1,1)],[((0,1),-3)])
private def unlinkedValue (v : Nat) : Int := if v == 0 || v == 5 then 1 else 0
private def linkedValue (v : Nat) : Int := if v < 8 then 1 else 0

theorem split_local_control : energy (lifted tiny) unlinkedValue = -2 ∧
    0 ≤ energy (split tiny) unlinkedValue ∧ energy (split tiny) linkedValue = -1 := by decide

theorem split_opposite_controls : SparseFrame (instanceOf [1,1]) ∧ SparseFrame (instanceOf [1]) ∧
    Feasible (instanceOf [1,1]).1 ∧ ¬Feasible (instanceOf [1]).1 := by
  refine ⟨partition_output_sparse _,partition_output_sparse _,(output_partition _).mpr ?_,fun h => ?_⟩
  · rw [mem_Partition_iff_sublist]
    exact ⟨[1],(List.Sublist.refl [1]).cons 1,by decide⟩
  · have impossible := (output_partition [1]).mp h
    rw [mem_Partition_iff_sublist] at impossible
    obtain ⟨ys,_,eq⟩ := impossible
    change 2*ys.sum = 1 at eq
    omega

private def ring (i : Nat) : List Key := [pairOf (4*i),pairOf (4*i+1),pairOf (4*i+2),pairOf (4*i+3)]

private def ringLinks (i : Nat) : List Coupling :=
  [(4*i,4*i+1),(4*i+1,4*i+2),(4*i+2,4*i+3),(4*i,4*i+3)].flatMap
    (fun p => bondRows (p,1))

private def ringRows : List Coupling := (List.range 5).flatMap ringLinks
private def ringRoster : List Key := (List.range 20).map pairOf

private theorem ring_owner (i : Nat) {p : Key} (h : p ∈ ring i) : p.1/8 = i := by
  simp only [ring,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only [pairOf] <;> omega

private theorem ring_in {i : Nat} (small : i < 5) : ring i ⊆ ringRoster := by
  intro p hp
  simp only [ring,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    exact List.mem_map_of_mem (List.mem_range.mpr (by omega))

private theorem ring_fixed (i : Fin 5) : ¬TwoSum.Forest.HasForest ringRows (ring i) zeroLayout := by
  have degrees : ((ring i).all fun p => decide (1 <
    (TwoSum.Forest.neighbours (TwoSum.Sparse.adjacency ringRows zeroLayout) (ring i) p).length)) = true := by
    fin_cases i <;> decide
  intro fit
  obtain ⟨p,hp,tip⟩ := TwoSum.Forest.has_tip fit (by simp [ring])
  have high : 1 < (TwoSum.Forest.neighbours (TwoSum.Sparse.adjacency ringRows zeroLayout) (ring i) p).length :=
    of_decide_eq_true (List.all_eq_true.mp degrees p hp)
  exact (Nat.not_lt_of_ge tip) high

private theorem resilient (removed : List Key) (cap : removed.length ≤ 4) :
    ¬ TwoSum.Forest.HasForest ringRows (ringRoster.filter (fun p => !(removed.contains p))) zeroLayout := by
  intro fit
  have free : ∃ i, i ∈ List.range 5 ∧ i ∉ removed.map (fun p => p.1/8) := by
    by_contra absent
    have covered : List.range 5 ⊆ removed.map (fun p => p.1/8) := by
      intro i h
      by_contra miss
      exact absent ⟨i,h,miss⟩
    have count := (List.nodup_range (n := 5)).length_le_of_subset covered
    simp only [List.length_range,List.length_map] at count
    omega
  obtain ⟨i,hi,free⟩ := free
  have small := List.mem_range.mp hi
  have kept : ring i ⊆ ringRoster.filter (fun p => !(removed.contains p)) := by
    intro p hp
    refine List.mem_filter.mpr ⟨ring_in small hp,?_⟩
    have absent : p ∉ removed := fun h => free ((ring_owner i hp) ▸ List.mem_map_of_mem h)
    simpa using absent
  have nd : ringRoster.Nodup := (List.nodup_range (n := 20)).map (f := pairOf) (fun x y eq => by
    have h := congrArg Prod.fst eq
    change 2*x = 2*y at h
    omega)
  have clean : (ring i).Nodup := by
    have base : ([4*i,4*i+1,4*i+2,4*i+3] : List Nat).Nodup :=
      List.nodup_range' (s := 4*i) (n := 4)
    exact base.map (f := pairOf) (fun x y eq => by
      have h := congrArg Prod.fst eq
      change 2*x = 2*y at h
      omega)
  exact ring_fixed ⟨i,small⟩ (TwoSum.Forest.peelable_subset clean (nd.filter _) kept fit)

theorem five_rings_outside_every_forest_baseline (l : TwoSum.Layout) :
    ¬ TwoSum.Forest.HasForest ringRows ringRoster l := by
  have small : TwoSum.Sparse.BoundedDegree 2 ringRows ringRoster zeroLayout :=
    (TwoSum.Sparse.degree_check_iff 2 ringRows ringRoster zeroLayout).mp (by decide)
  have nd : ringRoster.Nodup := by decide
  exact TwoSum.Forest.no_forest_after_resilient_cycles small nd (by decide) resilient l

theorem five_rings_declined : TwoSum.Forest.discover ringRows ringRoster = none := by
  cases h : TwoSum.Forest.discover ringRows ringRoster with
  | none => rfl
  | some p =>
    obtain ⟨perm,peels⟩ := TwoSum.Forest.discover_sound h
    exact (five_rings_outside_every_forest_baseline p.1 ⟨p.2,perm,peels⟩).elim

#eval (energy (lifted tiny) unlinkedValue,energy (split tiny) unlinkedValue,energy (split tiny) linkedValue)
#eval ((instanceOf [1,1]).2.length,(instanceOf [1]).2.length,(instanceOf [1,1]).1.2.length,
  (instanceOf [1]).1.2.length)

#print axioms split_local_control
#print axioms split_opposite_controls
#print axioms five_rings_outside_every_forest_baseline
#print axioms five_rings_declined

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
