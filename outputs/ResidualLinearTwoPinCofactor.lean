import ResidualLinearTwoPinSixRows

namespace CanonicalResidual.LinearTwoPinMinimum

open Cslib.Logic.PL Finset DistinctSupports

abbrev Row := Clause Nat

def withoutNames (r : Row) (ns : Finset Nat) : Row := r.filter fun l => decide (l.1 ∉ ns)

theorem without_support (r : Row) (ns : Finset Nat) : support (withoutNames r ns) = support r \ ns := by
  ext v
  constructor
  · intro used
    obtain ⟨l,hl,same⟩ := support_mem.mp used
    obtain ⟨here,away⟩ := List.mem_filter.mp hl
    exact Finset.mem_sdiff.mpr ⟨support_mem.mpr ⟨l,here,same⟩,same ▸ of_decide_eq_true away⟩
  · intro used
    obtain ⟨here,away⟩ := Finset.mem_sdiff.mp used
    obtain ⟨l,hl,same⟩ := support_mem.mp here
    exact support_mem.mpr ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true (same.symm ▸ away)⟩,same⟩

theorem restrict_view {f : CNF Nat} {ps d : Row} (used : d ∈ f.restrictList ps) :
    ∃ r ∈ f, d = withoutNames r ((ps.map Prod.fst).toFinset) := HornPair.restrictList_view used

theorem cofactor_linear {f : CNF Nat} (shape : HornPair.LinearThree f) (ps : Row) :
    Linear (f.restrictList ps).toFinset := by
  intro r hr s hs different
  obtain ⟨p,hp,er⟩ := restrict_view (List.mem_toFinset.mp hr)
  obtain ⟨q,hq,es⟩ := restrict_view (List.mem_toFinset.mp hs)
  have apart : p ≠ q := fun eq => different (er.trans (eq ▸ es.symm))
  rw [er,es,without_support,without_support]
  exact (Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)).trans
    (shape.2 p hp q hq apart)

private theorem names_noDup {f : CNF Nat} (shape : HornPair.LinearThree f) {r : Row} (used : r ∈ f) :
    (r.map Prod.fst).Nodup := by
  obtain ⟨len,names⟩ := shape.1 r used
  apply Twin.BinaryConsequences.nodup_of_full_card
  rw [List.length_map]
  exact names.trans len.symm

theorem support_length_of_residual {f : CNF Nat} (shape : HornPair.LinearThree f) {ps d : Row}
    (used : d ∈ f.restrictList ps) : (support d).card = d.length := by
  obtain ⟨r,hr,eq⟩ := restrict_view used
  have sub : d.Sublist r := eq ▸ List.filter_sublist
  have distinct := (sub.map Prod.fst).nodup (names_noDup shape hr)
  change (d.map Prod.fst).toFinset.card = d.length
  rw [List.toFinset_card_of_nodup distinct,List.length_map]

theorem residual_at_most_three {f : CNF Nat} (shape : HornPair.LinearThree f) {ps d : Row}
    (used : d ∈ f.restrictList ps) : (support d).card ≤ 3 := by
  obtain ⟨r,hr,eq⟩ := restrict_view used
  rw [eq,without_support,← (shape.1 r hr).2]
  exact Finset.card_le_card Finset.sdiff_subset

abbrev twoPins (u v : Nat) (a b : Bool) : Row := [(u,a),(v,b)]

private theorem pinned_names (u v : Nat) (a b : Bool) : ((twoPins u v a b).map Prod.fst).toFinset = {u,v} :=
  HornPair.pins_pair u v a b

theorem two_pin_nonempty {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat} {a b : Bool} {d : Row}
    (used : d ∈ f.restrictList (twoPins u v a b)) : 1 ≤ (support d).card := by
  obtain ⟨r,hr,eq⟩ := restrict_view used
  rw [eq,without_support,pinned_names]
  have count := Finset.card_sdiff_add_card_inter (support r) ({u,v} : Finset Nat)
  have small := (Finset.card_le_card (Finset.inter_subset_right : support r ∩ {u,v} ⊆ {u,v})).trans (DistinctSupports.card_pair u v)
  rw [(shape.1 r hr).2] at count
  omega

private def anchored (f : CNF Nat) (ns : Finset Nat) (x : Nat) (d : Row) : Prop :=
  ∃ r ∈ f, d = withoutNames r ns ∧ x ∈ support r

private theorem binary_anchor {f : CNF Nat} (shape : HornPair.LinearThree f) {u v : Nat} {a b : Bool} {d : Row}
    (used : d ∈ f.restrictList (twoPins u v a b)) (two : (support d).card = 2) :
    anchored f {u,v} u d ∨ anchored f {u,v} v d := by
  obtain ⟨r,hr,eq⟩ := restrict_view used
  rw [pinned_names] at eq
  have count := Finset.card_sdiff_add_card_inter (support r) ({u,v} : Finset Nat)
  rw [← without_support,← eq,two,(shape.1 r hr).2] at count
  obtain ⟨w,whereAt⟩ := Finset.card_pos.mp (show 0 < (support r ∩ {u,v}).card by omega)
  obtain ⟨on,which⟩ := Finset.mem_inter.mp whereAt
  rcases Finset.mem_insert.mp which with rfl | last
  · exact .inl ⟨r,hr,eq,on⟩
  · obtain rfl := Finset.mem_singleton.mp last
    exact .inr ⟨r,hr,eq,on⟩

private theorem same_anchor_disjoint {f : CNF Nat} (shape : HornPair.LinearThree f) {ns : Finset Nat} {x : Nat}
    (set : x ∈ ns) {r s : Row} (different : r ≠ s) (one : anchored f ns x r) (two : anchored f ns x s) :
    Disjoint (support r) (support s) := by
  apply Finset.disjoint_left.mpr
  intro v vr vs
  obtain ⟨p,hp,ep,px⟩ := one
  obtain ⟨q,hq,eq,qx⟩ := two
  have separate : p ≠ q := fun same => different (ep.trans (same ▸ eq.symm))
  rw [ep,without_support] at vr
  rw [eq,without_support] at vs
  obtain ⟨vp,vOutside⟩ := Finset.mem_sdiff.mp vr
  have vq := (Finset.mem_sdiff.mp vs).1
  have inBoth : ({v,x} : Finset Nat) ⊆ support p ∩ support q := by
    intro w used
    rcases Finset.mem_insert.mp used with rfl | last
    · exact Finset.mem_inter.mpr ⟨vp,vq⟩
    · obtain rfl := Finset.mem_singleton.mp last
      exact Finset.mem_inter.mpr ⟨px,qx⟩
  have lower := Finset.card_le_card inBoth
  have small := shape.2 p hp q hq separate
  have differentNames : v ≠ x := fun eq => vOutside (eq.symm ▸ set)
  rw [Finset.card_pair differentNames] at lower
  omega

theorem two_pin_capacity {f : CNF Nat} (shape : HornPair.LinearThree f) (u v : Nat) (a b : Bool)
    (s : Rows) (sub : s ⊆ (f.restrictList (twoPins u v a b)).toFinset) :
    (binaries s).card ≤ 2 * ((alphabet s).card / 2) := by
  classical
  let left := (binaries s).filter (anchored f {u,v} u)
  let right := (binaries s).filter fun r => ¬ anchored f {u,v} u r
  have cover : left.card + right.card = (binaries s).card := Finset.card_filter_add_card_filter_not ..
  have cap (g : Rows) (x : Nat) (inPins : x ∈ ({u,v} : Finset Nat)) (given : g ⊆ binaries s)
      (located : ∀ d ∈ g, anchored f {u,v} x d) : g.card ≤ (alphabet s).card / 2 := by
    have pairwise : (g : Set Row).PairwiseDisjoint support := by
      intro d hd e he apart
      exact same_anchor_disjoint shape inPins apart (located d hd) (located e he)
    have incl : g.biUnion support ⊆ alphabet s := by
      intro x used
      obtain ⟨r,hr,hx⟩ := Finset.mem_biUnion.mp used
      exact Finset.mem_biUnion.mpr ⟨r,(Finset.mem_filter.mp (given hr)).1,hx⟩
    have bound := Finset.card_le_card incl
    have each : ∀ r ∈ g, (support r).card = 2 := fun r hr => (Finset.mem_filter.mp (given hr)).2
    rw [Finset.card_biUnion pairwise,Finset.sum_congr rfl each,Finset.sum_const_nat (fun _ _ => rfl)] at bound
    omega
  have lead := cap left u (by simp) (Finset.filter_subset _ _) (fun r hr => (Finset.mem_filter.mp hr).2)
  have tail := cap right v (by simp) (Finset.filter_subset _ _) (fun r hr => by
    obtain ⟨bin,no⟩ := Finset.mem_filter.mp hr
    obtain ⟨used,size⟩ := Finset.mem_filter.mp bin
    exact (binary_anchor shape (List.mem_toFinset.mp (sub used)) size).resolve_left no)
  omega

theorem two_pin_binary_degree {f : CNF Nat} (shape : HornPair.LinearThree f) (u v : Nat) (a b : Bool)
    (s : Rows) (sub : s ⊆ (f.restrictList (twoPins u v a b)).toFinset) (x : Nat) :
    ((binaries s).filter fun r => x ∈ support r).card ≤ 2 := by
  classical
  let hits := (binaries s).filter fun r => x ∈ support r
  let left := hits.filter (anchored f {u,v} u)
  let right := hits.filter fun r => ¬ anchored f {u,v} u r
  have cover : left.card + right.card = hits.card := Finset.card_filter_add_card_filter_not ..
  have cap (g : Rows) (side : Nat) (live : side ∈ ({u,v} : Finset Nat)) (sub : g ⊆ hits)
      (locates : ∀ r ∈ g, anchored f {u,v} side r) : g.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr t ht
    by_contra different
    have separate := same_anchor_disjoint shape live different (locates r hr) (locates t ht)
    exact Finset.disjoint_left.mp separate (Finset.mem_filter.mp (sub hr)).2 (Finset.mem_filter.mp (sub ht)).2
  have lead := cap left u (by simp) (Finset.filter_subset _ _) (fun r hr => (Finset.mem_filter.mp hr).2)
  have tail := cap right v (by simp) (Finset.filter_subset _ _) (fun r hr => by
    obtain ⟨on,no⟩ := Finset.mem_filter.mp hr
    obtain ⟨bin,_⟩ := Finset.mem_filter.mp on
    obtain ⟨used,size⟩ := Finset.mem_filter.mp bin
    exact (binary_anchor shape (List.mem_toFinset.mp (sub used)) size).resolve_left no)
  change hits.card ≤ 2
  omega

end CanonicalResidual.LinearTwoPinMinimum
