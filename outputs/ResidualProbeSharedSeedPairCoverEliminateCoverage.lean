import ResidualProbeSharedSeedPairCoverEliminateNative
import ResidualProbeSharedSeedPairCoverSeparatorPackingCoverage

/-! Certain sparse interactions can be eliminated at any input length. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate

open Cslib.Logic.PL Cslib.Complexity Function
open TwinQuotient (WeightedQuery)

def LinearLayout (rank : Nat → Nat) (ts : Network) : Prop :=
  ∀ t ∈ ts, ∀ x ∈ t.1, ∀ y ∈ t.1, rank x ≤ rank y+1

theorem linear_boundary {rank : Nat → Nat} {ts : Network}
    (injective : Injective rank) (layout : LinearLayout rank ts) (active : names ts ≠ []) :
    ∃ v ∈ names ts, (boundary ts v).length ≤ 1 := by
  let ranks := ((names ts).map rank).toFinset
  obtain ⟨a,used⟩ := List.exists_mem_of_ne_nil (l := names ts) active
  have inhabited : ranks.Nonempty := ⟨rank a,List.mem_toFinset.mpr (List.mem_map_of_mem used)⟩
  have minimum := List.mem_toFinset.mp (Finset.min'_mem ranks inhabited)
  obtain ⟨v,there,eq⟩ := List.mem_map.mp minimum
  have nextRank (x : Nat) (member : x ∈ boundary ts v) : rank x = rank v+1 := by
    obtain ⟨inside,other⟩ := mem_boundary.mp member
    obtain ⟨t,inBucket,seen⟩ := mem_names.mp inside
    obtain ⟨present,center⟩ := mem_bucket.mp inBucket
    have big := layout t present x seen v center
    have rankActive : rank x ∈ ranks := List.mem_toFinset.mpr
      (List.mem_map_of_mem (mem_names.mpr ⟨t,present,seen⟩))
    have small := Finset.min'_le ranks (rank x) rankActive
    rw [← eq] at small
    have different : rank x ≠ rank v := fun h => other (injective h)
    omega
  refine ⟨v,there,?_⟩
  cases found : boundary ts v with
  | nil => simp
  | cons x rest =>
    have hx : x ∈ boundary ts v := by simp [found]
    have singleton : boundary ts v ⊆ [x] := by
      intro y hy
      exact List.mem_singleton.mpr (injective ((nextRank y hy).trans (nextRank x hx).symm))
    have unique : (boundary ts v).Nodup := (List.nodup_dedup _).filter _
    simpa only [found,List.length_cons,List.length_nil] using unique.length_le_of_subset singleton

theorem advance_linear {rank : Nat → Nat} {ts : Network} (limit : Nat) (layout : LinearLayout rank ts) :
    LinearLayout rank (advance limit 1 ts) := by
  cases found : select 1 ts with
  | none => simpa [advance,found] using layout
  | some v =>
    intro t ht x hx y hy
    simp only [advance,found,Option.elim_some,List.mem_cons] at ht
    rcases ht with rfl | other
    · have fit := (select_some found).2
      by_cases eq : x = y
      · subst y
        omega
      · have members : [x,y] ⊆ boundary ts v := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | last
          · exact hx
          · exact List.mem_singleton.mp last ▸ hy
        have size := (show [x,y].Nodup by simp [eq]).length_le_of_subset members
        simp only [List.length_cons,List.length_nil] at size
        omega
    · exact layout t (mem_outside.mp other).1 x hx y hy

theorem settle_linear_empty {rank : Nat → Nat} {ts : Network} (limit : Nat)
    (injective : Injective rank) (layout : LinearLayout rank ts) :
    names (settle limit 1 ts) = [] := by
  have lift (n : Nat) : LinearLayout rank ((advance limit 1)^[n] ts) := by
    induction n with
    | zero => exact layout
    | succ n ih =>
      rw [iterate_succ_apply']
      exact advance_linear limit ih
  by_contra present
  obtain ⟨v,hv,small⟩ := linear_boundary injective (lift _) present
  have stopped := settle_stuck limit 1 ts
  exact List.find?_eq_none.mp stopped _ hv (decide_eq_true small)

theorem compile_linear {rank : Nat → Nat} {q : WeightedQuery}
    (along : ∀ e ∈ q.1.1, rank e.1 ≤ rank e.2+1 ∧ rank e.2 ≤ rank e.1+1) :
    LinearLayout rank (compile q) := by
  intro t ht x hx y hy
  rcases List.mem_append.mp ht with unary | pair
  · obtain ⟨u,_,rfl⟩ := List.mem_map.mp unary
    have sx : x = u := List.mem_singleton.mp hx
    have sy : y = u := List.mem_singleton.mp hy
    subst x
    subst y
    omega
  · obtain ⟨e,member,rfl⟩ := List.mem_map.mp pair
    change x ∈ [e.1,e.2].dedup at hx
    change y ∈ [e.1,e.2].dedup at hy
    have sx : x = e.1 ∨ x = e.2 := by simpa using hx
    have sy : y = e.1 ∨ y = e.2 := by simpa using hy
    have ⟨first,second⟩ := along e member
    rcases sx with rfl | rfl <;> rcases sy with rfl | rfl <;> omega

theorem run_linear {rank : Nat → Nat} {q : WeightedQuery} (injective : Injective rank)
    (along : ∀ e ∈ q.1.1, rank e.1 ≤ rank e.2+1 ∧ rank e.2 ≤ rank e.1+1) :
    ∃ b, run 1 q = some b ∧ (b = true ↔ TwinQuotient.weightedWithin q) := by
  have empty := settle_linear_empty q.2 injective (compile_linear along)
  have found : run 1 q = some (decide (energy (settle q.2 1 (compile q)) [] ≤ q.2)) := by
    simp [run,decideWithin,empty]
  exact ⟨_,found,run_exact found⟩

namespace Examples

private def unitQuery (g : Edges) (limit : Nat) : WeightedQuery :=
  ((g,(vertices g).map fun x => (x,1)),limit)

open SeparatorWitness.Packing.Examples (pentagon pathEight)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem path_control :
    SeparatorWitness.Packing.run 1 (unitQuery pathEight 4) = none ∧
    run 1 (unitQuery pathEight 4) = some true ∧
    run 1 (unitQuery pathEight 3) = some false := by decide

theorem cycle_control :
    run 1 (unitQuery pentagon 3) = none ∧
    run 2 (unitQuery pentagon 3) = some true ∧
    run 2 (unitQuery pentagon 2) = some false := by decide

def cliqueFour : Edges := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem clique_control :
    run 2 (unitQuery cliqueFour 3) = none ∧
    run 3 (unitQuery cliqueFour 3) = some true ∧
    run 3 (unitQuery cliqueFour 2) = some false := by decide

end Examples

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate
