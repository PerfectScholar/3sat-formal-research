import ResidualNAEColorExtension

/-! The small-union inequality forces a double leaf without choosing any coloring. -/
namespace CanonicalResidual.NAE

open scoped BigOperators

theorem two_private_vertices {es : Hypergraph} (uniform : ThreeUniform es)
    (expands : 2*es.card+1 ≤ (es.biUnion id).card) :
    ∃ e ∈ es, ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧
      x ∉ (es.erase e).biUnion id ∧ y ∉ (es.erase e).biUnion id := by
  classical
  let dom := es.biUnion id
  let leaves := dom.filter (fun v => degree es v = 1)
  let shared_ := dom \ leaves
  have private_sum : (∑ v ∈ leaves, degree es v) = leaves.card := by
    rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)]
    simp [leaves]
  have shared_sum : 2*shared_.card ≤ ∑ v ∈ shared_, degree es v := by
    have point (v : Nat) (hv : v ∈ shared_) : 2 ≤ degree es v := by
      obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hv
      have pos := degree_positive yes
      have ne : degree es v ≠ 1 := fun h => no (Finset.mem_filter.mpr ⟨yes,h⟩)
      omega
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := shared_) point
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun v => degree es v = 1) dom)
  have total := Finset.sum_sdiff (f := degree es)
    (Finset.filter_subset (fun v => degree es v = 1) dom)
  change (∑ v ∈ shared_, degree es v) + (∑ v ∈ leaves, degree es v) =
    ∑ v ∈ es.biUnion id, degree es v at total
  rw [private_sum,degree_total _ uniform] at total
  have many : es.card < leaves.card := by
    change shared_.card + leaves.card = dom.card at partition
    change 2*es.card+1 ≤ dom.card at expands
    omega
  have exists_edge : ∃ e ∈ es, 1 < (e ∩ leaves).card := by
    by_contra no
    have few (e : Finset Nat) (he : e ∈ es) : (e ∩ leaves).card ≤ 1 :=
      Nat.le_of_not_gt (fun bigger => no ⟨e,he,bigger⟩)
    have count : (∑ e ∈ es, (e ∩ leaves).card) ≤ es.card := by
      simpa using Finset.sum_le_sum (s := es) few
    rw [← degree_sum,private_sum] at count
    omega
  obtain ⟨e,he,size⟩ := exists_edge
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp size
  have off {v : Nat} (hv : v ∈ e ∩ leaves) : v ∉ (es.erase e).biUnion id := by
    intro hit
    obtain ⟨q,hq,hv'⟩ := Finset.mem_biUnion.mp hit
    exact leaf_occurs_once he (Finset.mem_inter.mp hv).1
      (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2 q hq hv'
  exact ⟨e,he,x,(Finset.mem_inter.mp hx).1,y,(Finset.mem_inter.mp hy).1,ne,off hx,off hy⟩

end CanonicalResidual.NAE
