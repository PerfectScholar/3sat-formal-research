import ResidualLinearTwoPinFourNames

namespace CanonicalResidual.LinearTwoPinMinimum

open Cslib.Logic.PL Finset DistinctSupports

def binaries (s : Rows) : Rows := s.filter fun r => (support r).card = 2

theorem binary_triple_count {s : Rows} (sizes : ∀ r ∈ s, 2 ≤ (support r).card ∧ (support r).card ≤ 3) :
    (binaries s).card + (triples s).card = s.card := by
  have same : triples s = s.filter (fun x => ¬ (support x).card = 2) := by
    apply Finset.filter_congr
    intro r hr
    obtain ⟨small,large⟩ := sizes r hr
    omega
  rw [same,binaries,Finset.card_filter_add_card_filter_not]

private theorem support_exclude (r : Clause Nat) (z : Nat) :
    support (r.filter fun l => decide (l.1 ≠ z)) = (support r).erase z := by
  ext v
  constructor
  · intro used
    obtain ⟨l,hl,same⟩ := support_mem.mp used
    obtain ⟨inRow,neq⟩ := List.mem_filter.mp hl
    exact Finset.mem_erase.mpr ⟨same ▸ of_decide_eq_true neq,support_mem.mpr ⟨l,inRow,same⟩⟩
  · intro used
    obtain ⟨neq,inRow⟩ := Finset.mem_erase.mp used
    obtain ⟨l,hl,same⟩ := support_mem.mp inRow
    exact support_mem.mpr ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true (same.symm ▸ neq)⟩,same⟩

theorem two_triples_five_names_sat {f : Rows} (linear : Linear f)
    (sizes : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3)
    (names : (alphabet f).card = 5) (two : (triples f).card = 2) : Sat f := by
  classical
  obtain ⟨r,s,apart,these⟩ := Finset.card_eq_two.mp two
  have one : r ∈ triples f := by simp [these]
  have other : s ∈ triples f := by simp [these]
  obtain ⟨inR,sizeR⟩ := Finset.mem_filter.mp one
  obtain ⟨inS,sizeS⟩ := Finset.mem_filter.mp other
  have upper (r : Clause Nat) (used : r ∈ f) : support r ⊆ alphabet f :=
    fun v hv => Finset.mem_biUnion.mpr ⟨r,used,hv⟩
  have unionSub := Finset.union_subset (upper r inR) (upper s inS)
  have unionUpper := Finset.card_le_card unionSub
  have overlap := linear r inR s inS apart
  have math := Finset.card_union_add_card_inter (support r) (support s)
  rw [names] at unionUpper
  rw [sizeR,sizeS] at math
  have common : (support r ∩ support s).card = 1 := by omega
  have unionEq : support r ∪ support s = alphabet f := Finset.eq_of_subset_of_card_le unionSub (by omega)
  obtain ⟨z,only⟩ := Finset.card_eq_one.mp common
  have both : z ∈ support r ∩ support s := by simp [only]
  obtain ⟨zr,zs⟩ := Finset.mem_inter.mp both
  let r' := r.filter fun l => decide (l.1 ≠ z)
  let g := insert r' (binaries f)
  have tailSupport : support r' = (support r).erase z := support_exclude ..
  have tailSize : (support r').card = 2 := by
    rw [tailSupport]
    have split := Finset.card_erase_add_one zr
    omega
  have gBinary (u : Clause Nat) (hu : u ∈ g) : (support u).card = 2 := by
    rcases Finset.mem_insert.mp hu with rfl | b
    · exact tailSize
    · exact (Finset.mem_filter.mp b).2
  have againstTail (u : Clause Nat) (hu : u ∈ binaries f) : (support r' ∩ support u).card ≤ 1 := by
    obtain ⟨used,size⟩ := Finset.mem_filter.mp hu
    have other : r ≠ u := by
      intro eq
      rw [← eq,sizeR] at size
      omega
    have sub : support r' ⊆ support r := tailSupport ▸ Finset.erase_subset _ _
    exact (Finset.card_le_card (Finset.inter_subset_inter sub (Finset.Subset.refl _))).trans (linear r inR u used other)
  have gLinear : Linear g := by
    intro u hu v hv different
    rcases Finset.mem_insert.mp hu with rfl | bu <;> rcases Finset.mem_insert.mp hv with rfl | bv
    · contradiction
    · exact againstTail v bv
    · rw [Finset.inter_comm]
      exact againstTail u bu
    · exact linear u (Finset.mem_filter.mp bu).1 v (Finset.mem_filter.mp bv).1 different
  have checkBinary (u : Clause Nat) (hu : u ∈ binaries f) : z ∉ support u := by
    obtain ⟨original,size⟩ := Finset.mem_filter.mp hu
    intro on
    have otherName : ∃ v ∈ support u,v ≠ z := by
      by_contra no
      have sub : support u ⊆ {z} := fun v hv => Finset.mem_singleton.mpr
        (Classical.byContradiction fun neq => no ⟨v,hv,neq⟩)
      have tooSmall := Finset.card_le_card sub
      simp [size] at tooSmall
    obtain ⟨v,hv,neq⟩ := otherName
    have union : v ∈ support r ∨ v ∈ support s := Finset.mem_union.mp (unionEq.symm ▸ upper u original hv)
    have blocked (t : Clause Nat) (ht : t ∈ f) (sz : (support t).card = 3) (vz : z ∈ support t) (vv : v ∈ support t) : False := by
      have different : u ≠ t := fun same => by rw [same,sz] at size; omega
      have small := linear u original t ht different
      have inc : ({v,z} : Finset Nat) ⊆ support u ∩ support t := by
        intro w used
        rcases Finset.mem_insert.mp used with rfl | last
        · exact Finset.mem_inter.mpr ⟨hv,vv⟩
        · obtain rfl := Finset.mem_singleton.mp last
          exact Finset.mem_inter.mpr ⟨on,vz⟩
      have big := Finset.card_le_card inc
      rw [Finset.card_pair neq] at big
      omega
    exact union.elim (blocked r inR sizeR zr) (blocked s inS sizeS zs)
  let remaining := (alphabet f).erase z
  let missing := (support s).erase z
  have four : remaining.card = 4 := by
    have active := upper r inR zr
    have size := Finset.card_erase_add_one active
    change remaining.card + 1 = (alphabet f).card at size
    omega
  have missingSize : missing.card = 2 := by
    have size := Finset.card_erase_add_one zs
    change missing.card + 1 = (support s).card at size
    omega
  have fitMissing : missing ⊆ remaining := Finset.erase_subset_erase z (upper s inS)
  have fitRow (u : Clause Nat) (hu : u ∈ g) : support u ⊆ remaining := by
    rcases Finset.mem_insert.mp hu with rfl | b
    · rw [tailSupport]
      exact Finset.erase_subset_erase z (upper r inR)
    · exact fun v hv => Finset.mem_erase.mpr
        ⟨fun eq => checkBinary u b (eq ▸ hv),upper u (Finset.mem_filter.mp b).1 hv⟩
  have absent (u : Clause Nat) (hu : u ∈ g) : support u ≠ missing := by
    intro same
    rcases Finset.mem_insert.mp hu with rfl | short
    · have included : support r' ⊆ support r ∩ support s := fun v hv =>
        Finset.mem_inter.mpr ⟨Finset.erase_subset _ _ (tailSupport ▸ hv),Finset.erase_subset _ _ (same ▸ hv)⟩
      have large := Finset.card_le_card included
      omega
    · obtain ⟨inF,size⟩ := Finset.mem_filter.mp short
      have distinct : u ≠ s := fun eq => by rw [eq,sizeS] at size; omega
      have small := linear u inF s inS distinct
      have sub : support u ⊆ support s := same.symm ▸ Finset.erase_subset _ _
      rw [Finset.inter_eq_left.mpr sub,size] at small
      omega
  obtain ⟨a,done⟩ := missing_edge_sat gLinear gBinary four missingSize fitMissing fitRow absent
  obtain ⟨⟨v,b⟩,holdsS,same⟩ := support_mem.mp zs
  have vz : v = z := same
  subst v
  let value := Function.update a z b
  have carry (u : Clause Nat) (good : u ∈ g) (away : z ∉ support u) : u.eval value = true := by
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp (done u good)
    have different : l.1 ≠ z := fun eq => away (support_mem.mpr ⟨l,used,eq⟩)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simpa [value,different] using yes⟩
  refine ⟨value,fun u hu => ?_⟩
  by_cases three : (support u).card = 3
  · have isOne : u ∈ ({r,s} : Rows) := these ▸ Finset.mem_filter.mpr ⟨hu,three⟩
    rcases Finset.mem_insert.mp isOne with rfl | last
    · have works := carry r' (Finset.mem_insert_self _ _) (tailSupport.symm ▸ Finset.notMem_erase _ _)
      obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp works
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp used).1,on⟩
    · obtain rfl := Finset.mem_singleton.mp last
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(z,b),holdsS,by simp [value]⟩
  · have bin : u ∈ binaries f := Finset.mem_filter.mpr ⟨hu,by have := sizes u hu; omega⟩
    exact carry u (Finset.mem_insert_of_mem bin) (checkBinary u bin)

theorem six_rows_sat {f : Rows} (linear : Linear f)
    (sizes : ∀ r ∈ f, 2 ≤ (support r).card ∧ (support r).card ≤ 3) (few : f.card ≤ 6)
    (capacity : ∀ s ⊆ f, (binaries s).card ≤ 2 * ((alphabet s).card / 2)) : Sat f := by
  classical
  by_contra unsat
  obtain ⟨s,within,bad,deficit⟩ := maximum_deficit_conflict unsat
  have shape : Linear s := fun r hr u hu => linear r (within hr) u (within hu)
  have widths : ∀ r ∈ s, 2 ≤ (support r).card ∧ (support r).card ≤ 3 := fun r hr => sizes r (within hr)
  have cap : s.card ≤ 6 := (Finset.card_le_card within).trans few
  have rows : s.card = 6 := by
    by_contra small
    exact bad (at_most_five_sat shape widths (by omega))
  have vars : (alphabet s).card ≤ 5 := by omega
  have count := binary_triple_count widths
  have permits := capacity s within
  have charged := pair_charge shape widths
  have binMax : (binaries s).card ≤ 4 := by omega
  have triMin : 2 ≤ (triples s).card := by omega
  have five : (alphabet s).card = 5 := by
    by_contra neq
    have four : (alphabet s).card ≤ 4 := by omega
    have small := Nat.choose_le_choose 2 four
    have value : (4 : Nat).choose 2 = 6 := by decide
    rw [value] at small
    omega
  rw [five] at charged
  have ten : (5 : Nat).choose 2 = 10 := by decide
  rw [ten] at charged
  exact bad (two_triples_five_names_sat shape widths five (by omega))

end CanonicalResidual.LinearTwoPinMinimum
