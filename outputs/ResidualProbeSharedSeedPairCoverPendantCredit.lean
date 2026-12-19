import ResidualProbeSharedSeedPairCoverLeafCredit
import ResidualProbeSharedSeedPairCoverAdditiveFactors

/-! Absorb an attached region into a constant payment and a credit at its only port. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit

open Function
open TwinQuotient (WeightedQuery weightedWithin readWeight)
open CoverPlateau (inner need ports allNeed score listScore LocalMin LocalCover)

def discount (weights : Edges) (u lo hi : Nat) : Nat := min (hi-lo) (readWeight weights u)

def payment (weights : Edges) (u lo hi : Nat) : Nat := lo + discount weights u lo hi

def contract (q : WeightedQuery) (xs : List Nat) (u lo hi : Nat) : WeightedQuery :=
  ((Pivot.drop q.1.1 xs,LeafCredit.lowerWeight q.1.2 u (discount q.1.2 u lo hi)),
    q.2 - payment q.1.2 u lo hi)

private theorem all_need_single {g : Edges} {xs : List Nat} {u : Nat} (boundary : ports g xs = [u]) :
    (allNeed g xs).toFinset = (need g xs u).toFinset := by
  ext x
  simp [CoverPlateau.mem_allNeed,CoverPlateau.mem_need,boundary]

theorem plateau_single {g weights : Edges} {xs : List Nat} {u lo hi : Nat}
    (boundary : ports g xs = [u])
    (empty : LocalMin g weights xs ∅ lo) (one : LocalMin g weights xs (need g xs u).toFinset hi) :
    CoverPlateau.Plateau g weights xs lo hi := by
  refine ⟨empty,?_ ,?_⟩
  · rw [all_need_single boundary]
    exact one
  · intro z hz
    have same : z = u := by simpa [boundary] using hz
    exact same.symm ▸ one

private theorem proxy_absent {g : Edges} {xs : List Nat} {r : Nat} (inside : r ∈ xs) :
    r ∉ vertices (Pivot.drop g xs) := by
  intro h
  obtain ⟨e,he,side⟩ := vertices_iff.mp h
  obtain ⟨_,first,second⟩ := Pivot.drop_iff.mp he
  exact side.elim (fun eq => first (eq ▸ inside)) (fun eq => second (eq ▸ inside))

private theorem proxy_neighbors {g : Edges} {xs : List Nat} {r u : Nat} (inside : r ∈ xs)
    (boundary : ports g xs = [u]) : LeafCredit.IsLeaf (CoverPlateau.replacement g xs r) r u := by
  have port : u ∈ ports g xs := by simp [boundary]
  have away := (CoverPlateau.mem_ports.mp port).1
  have distinct : r ≠ u := fun eq => away (eq ▸ inside)
  have form : CoverPlateau.replacement g xs r = Pivot.drop g xs ++ [(r,u)] := by
    simp [CoverPlateau.replacement,boundary]
  have tip (x : Nat) : x ∈ Pivot.neighbors (CoverPlateau.replacement g xs r) r ↔ x = u := by
    rw [Pivot.neighbors_iff,form]
    have left : (r,x) ∉ Pivot.drop g xs := fun h => (Pivot.drop_iff.mp h).2.1 inside
    have right : (x,r) ∉ Pivot.drop g xs := fun h => (Pivot.drop_iff.mp h).2.2 inside
    simp [left,right,distinct]
  have unique := Pivot.neighbors_nodup (CoverPlateau.replacement g xs r) r
  have sameMem : ∀ x, x ∈ Pivot.neighbors (CoverPlateau.replacement g xs r) r ↔ x ∈ [u] :=
    fun x => (tip x).trans List.mem_singleton.symm
  have permutation := (List.perm_ext_iff_of_nodup unique (List.nodup_singleton u)).mpr sameMem
  exact ⟨distinct,List.perm_singleton.mp permutation⟩

private theorem erase_proxy {g : Edges} {xs : List Nat} {r u : Nat} (inside : r ∈ xs)
    (boundary : ports g xs = [u]) :
    Pivot.drop (CoverPlateau.replacement g xs r) [r] = Pivot.drop g xs := by
  have remains : Pivot.drop (Pivot.drop g xs) [r] = Pivot.drop g xs := by
    apply List.filter_eq_self.mpr
    intro e he
    obtain ⟨_,first,second⟩ := Pivot.drop_iff.mp he
    have left : e.1 ≠ r := fun eq => first (eq.symm ▸ inside)
    have right : e.2 ≠ r := fun eq => second (eq.symm ▸ inside)
    simp [left,right]
  simp only [CoverPlateau.replacement,boundary,List.map_cons,List.map_nil]
  have concat : ∀ a b : Edges, Pivot.drop (a ++ b) [r] = Pivot.drop a [r] ++ Pivot.drop b [r] := by
    intro a b
    exact List.filter_append a b
  rw [concat,remains]
  simp [Pivot.drop]

private theorem prices_off_name {g w w' : Edges} {r : Nat} (absent : r ∉ vertices g)
    (same : ∀ x, x ≠ r → readWeight w x = readWeight w' x) (budget : Nat) :
    weightedWithin ((g,w),budget) ↔ weightedWithin ((g,w'),budget) := by
  have lift {a b : Edges} (agree : ∀ x, x ≠ r → readWeight a x = readWeight b x)
      (answer : weightedWithin ((g,a),budget)) : weightedWithin ((g,b),budget) := by
    obtain ⟨s,hit,price⟩ := answer
    let t := s.erase r
    refine ⟨t,?_,?_⟩
    · intro e he
      have notLeft : e.1 ≠ r := fun eq => absent (vertices_iff.mpr ⟨e,he,.inl eq.symm⟩)
      have notRight : e.2 ≠ r := fun eq => absent (vertices_iff.mpr ⟨e,he,.inr eq.symm⟩)
      exact (hit e he).imp
        (fun h => Finset.mem_erase.mpr ⟨notLeft,h⟩) (fun h => Finset.mem_erase.mpr ⟨notRight,h⟩)
    · have samePrice : score a t = score b t := by
        apply Finset.sum_congr rfl
        intro x hx
        exact agree x (Finset.mem_erase.mp hx).1
      have le : score a t ≤ score a s := Finset.sum_le_sum_of_subset (Finset.erase_subset r s)
      change score b t ≤ budget
      rw [← samePrice]
      exact le.trans price
  exact ⟨lift same,lift (fun x off => (same x off).symm)⟩

theorem contract_exact {q : WeightedQuery} {xs : List Nat} {u lo hi : Nat}
    (boundary : ports q.1.1 xs = [u])
    (noneForced : LocalMin q.1.1 q.1.2 xs ∅ lo)
    (allForced : LocalMin q.1.1 q.1.2 xs (need q.1.1 xs u).toFinset hi) :
    weightedWithin q ↔ payment q.1.2 u lo hi ≤ q.2 ∧ weightedWithin (contract q xs u lo hi) := by
  have isPort : u ∈ ports q.1.1 xs := by simp [boundary]
  obtain ⟨away,r,inside,_⟩ := CoverPlateau.mem_ports.mp isPort
  let virtual := CoverPlateau.reduced q xs r lo hi
  let m := discount q.1.2 u lo hi
  have distinct : r ≠ u := fun eq => away (eq ▸ inside)
  have pay : LeafCredit.payment virtual.1.2 r u = m := by
    simp [virtual,m,CoverPlateau.reduced,LeafCredit.payment,discount,CoverPlateau.retable,readWeight,distinct]
  have strip : LeafCredit.eraseLeaf virtual r u =
      ((Pivot.drop q.1.1 xs,CoverPlateau.retable (LeafCredit.lowerWeight q.1.2 u m) r (hi-lo)),q.2-lo-m) := by
    unfold LeafCredit.eraseLeaf
    rw [pay]
    change ((Pivot.drop (CoverPlateau.replacement q.1.1 xs r) [r],
      LeafCredit.lowerWeight (CoverPlateau.retable q.1.2 r (hi-lo)) u m),q.2-lo-m) = _
    rw [erase_proxy inside boundary]
    simp [LeafCredit.lowerWeight,CoverPlateau.retable,distinct]
  have noProxy := proxy_absent (g := q.1.1) inside
  have prices := prices_off_name noProxy
    (w := CoverPlateau.retable (LeafCredit.lowerWeight q.1.2 u m) r (hi-lo))
    (w' := LeafCredit.lowerWeight q.1.2 u m)
    (fun x diff => by simp [CoverPlateau.retable,readWeight,diff.symm]) (q.2-lo-m)
  have a := CoverPlateau.reduction_exact q inside (plateau_single boundary noneForced allForced)
  have b := LeafCredit.erase_leaf_exact (q := virtual) (proxy_neighbors inside boundary)
  change weightedWithin q ↔ lo ≤ q.2 ∧ weightedWithin virtual at a
  change weightedWithin virtual ↔ LeafCredit.payment virtual.1.2 r u ≤ q.2-lo ∧ _ at b
  rw [pay,strip,prices] at b
  rw [a,b]
  have budget : q.2-lo-m = q.2-(lo+m) := by omega
  rw [budget]
  change (lo ≤ q.2 ∧ m ≤ q.2-lo ∧ _) ↔ lo+m ≤ q.2 ∧ _
  exact ⟨fun h => ⟨by omega,h.2.2⟩,fun h => ⟨by omega,by omega,h.2⟩⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.PendantCredit
