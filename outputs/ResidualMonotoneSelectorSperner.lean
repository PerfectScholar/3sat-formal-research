import ResidualMonotoneSelectorReduction
import Mathlib.Combinatorics.SetFamily.LYM

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone

open Cslib.Logic.PL

set_option maxRecDepth 8500
set_option maxHeartbeats 2000000

private theorem in_keys {terms : Terms} {gs : List Gated} {pins : Pins} {xs : Keys}
    (used : xs ∈ basis terms gs pins) : xs ⊆ keys gs pins := by
  obtain ⟨live,_,rfl⟩ := observed_shape (List.mem_filter.mp used).1
  intro key localUse
  exact (List.mem_filter.mp localUse).1

theorem basis_inclusion_eq {terms : Terms} {gs : List Gated} {pins : Pins} {xs ys : Keys}
    (ha : xs ∈ basis terms gs pins) (hb : ys ∈ basis terms gs pins) (incl : xs ⊆ ys) :
    xs = ys := by
  classical
  have back : ys ⊆ xs := by
    by_contra reverse
    have old : strict xs ys = false := minimal_antichain ha hb
    have new := (strict_exact ..).mpr ⟨incl,reverse⟩
    exact Bool.false_ne_true (old.symm.trans new)
  obtain ⟨left,_,hl⟩ := observed_shape (List.mem_filter.mp ha).1
  obtain ⟨right,_,hr⟩ := observed_shape (List.mem_filter.mp hb).1
  have members (p : Pair) : p ∈ signature (keys gs pins) left ↔ p ∈ signature (keys gs pins) right := by
    rw [← hl,← hr]
    exact ⟨fun used => incl used,fun used => back used⟩
  rw [hl,hr]
  apply List.filter_congr
  intro p used
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun on => (List.mem_filter.mp ((members p).mp (List.mem_filter.mpr ⟨used,on⟩))).2,
    fun on => (List.mem_filter.mp ((members p).mpr (List.mem_filter.mpr ⟨used,on⟩))).2⟩

theorem basis_sperner (terms : Terms) (gs : List Gated) (pins : Pins) :
    (basis terms gs pins).length ≤ (keys gs pins).length.choose ((keys gs pins).length / 2) := by
  classical
  let root := (keys gs pins).toFinset
  let members := (basis terms gs pins).toFinset
  let encode (xs : Keys) : Finset ↥root := root.attach.filter (fun p => xs.contains p.1)
  let family := members.image encode
  have encodeBack {xs ys : Keys} (used : xs ∈ members) (incl : encode xs ⊆ encode ys) : xs ⊆ ys := by
    intro n hn
    have localUse := in_keys (List.mem_toFinset.mp used) hn
    let p : ↥root := ⟨n,List.mem_toFinset.mpr localUse⟩
    have inCode : p ∈ encode xs := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,List.contains_iff_mem.mpr hn⟩
    exact List.contains_iff_mem.mp (Finset.mem_filter.mp (incl inCode)).2
  have injective : Set.InjOn encode (↑members : Set Keys) := by
    intro xs hx ys hy eq
    exact basis_inclusion_eq (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
      (encodeBack hx (eq ▸ Finset.Subset.refl _))
  have antichain : IsAntichain (· ⊆ ·) (↑family : Set (Finset ↥root)) := by
    intro x hx y hy different included
    obtain ⟨xs,inBasis,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ys,also,rfl⟩ := Finset.mem_image.mp hy
    have same := basis_inclusion_eq (List.mem_toFinset.mp inBasis) (List.mem_toFinset.mp also)
      (encodeBack inBasis included)
    exact different (congrArg encode same)
  have count := antichain.sperner
  have distinct : (basis terms gs pins).Nodup := (List.nodup_dedup _).filter _
  have dim : Fintype.card ↥root = (keys gs pins).length := by
    rw [Fintype.card_coe]
    exact List.toFinset_card_of_nodup (List.nodup_dedup _)
  change (members.image encode).card ≤ _ at count
  rw [Finset.card_image_of_injOn injective,dim] at count
  simpa only [members,List.toFinset_card_of_nodup distinct] using count

theorem jobs_combined_bound (q : Query) :
    (jobs q).length ≤ min q.1.1.length ((keys q.1.2 q.2).length.choose ((keys q.1.2 q.2).length / 2)) := by
  apply le_min (jobs_count q)
  apply (List.dedup_sublist _).length_le.trans
  simpa only [List.length_map] using basis_sperner q.1.1 q.1.2 q.2

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone
