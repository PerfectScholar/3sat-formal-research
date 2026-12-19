import ResidualNAESelectorMotif
import ResidualPairFourBoundaryEntry

namespace CanonicalResidual.LiteralSelector.NAEMotif

open Cslib.Logic.PL
open CanonicalResidual.PairProjection (localRows touches)

set_option maxHeartbeats 1600000

def dense (n : Nat) : CNF Nat :=
  let vs := List.range n
  vs.flatMap fun i => vs.flatMap fun j => vs.flatMap fun k =>
    if i < j ∧ j < k then nae (i,true) (j,false) (k,false) else []

theorem dense_row {n i j k : Nat} (ij : i < j) (jk : j < k) (kn : k < n) :
    nae (i,true) (j,false) (k,false) ⊆ dense n := by
  intro r hr
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨k,List.mem_range.mpr kn,by simpa [ij,jk] using hr⟩⟩⟩

theorem dense_row_origin {n : Nat} {r : Clause Nat} (used : r ∈ dense n) :
    ∃ i j k : Nat,i < j ∧ j < k ∧ k < n ∧ r ∈ nae (i,true) (j,false) (k,false) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp used
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨k,hk,hit⟩ := List.mem_flatMap.mp hj
  by_cases order : i < j ∧ j < k
  · exact ⟨i,j,k,order.1,order.2,List.mem_range.mp hk,by simpa only [ite_eq_left order] using hit⟩
  · simp [order] at hit

theorem dense_eval_iff (n : Nat) (a : Nat → Bool) :
    (dense n).eval a = true ↔
      ∀ i j k : Nat,i < j → j < k → k < n → holds (a i) (!(a j)) (!(a k)) = true := by
  constructor
  · intro all i j k ij jk kn
    have one := (CNF.eval_eq_true_iff ..).mpr (fun _ used =>
      (CNF.eval_eq_true_iff ..).mp all _ (dense_row ij jk kn used))
    simpa [nae_eval,Literal.eval] using one
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,j,k,ij,jk,kn,seen⟩ := dense_row_origin hr
    have one : (nae (i,true) (j,false) (k,false)).eval a = true := by
      simpa [nae_eval,Literal.eval] using all i j k ij jk kn
    exact (CNF.eval_eq_true_iff ..).mp one r seen

private theorem pin_equal (a b c d : Bool)
    (first : holds a (!b) (!c) = true) (second : holds a (!b) (!d) = true)
    (last : holds b (!c) (!d) = true) : a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [holds]

theorem dense_symbolic {n : Nat} (size : 3 ≤ n) (a : Nat → Bool) :
    (dense n).eval a = true ↔
      (∀ i < n-2,a i = a 0) ∧ holds (a 0) (!(a (n-2))) (!(a (n-1))) = true := by
  rw [dense_eval_iff]
  constructor
  · intro h
    refine ⟨?_,h 0 (n-2) (n-1) (by omega) (by omega) (by omega)⟩
    intro i hi
    by_cases start : i = 0
    · simp [start]
    have h₁ := h 0 i (n-2) (by omega) hi (by omega)
    have h₂ := h 0 i (n-1) (by omega) (by omega) (by omega)
    have h₃ := h i (n-2) (n-1) hi (by omega) (by omega)
    exact (pin_equal _ _ _ _ h₁ h₂ h₃).symm
  · rintro ⟨core,tails⟩ i j k ij jk kn
    have first := core i (by omega)
    by_cases second : j < n-2
    · rw [first,core j second]
      cases a 0 <;> simp [holds]
    · have middle : j = n-2 := by omega
      have last : k = n-1 := by omega
      rwa [first,middle,last]

def equalRows (i : Nat) : CNF Nat := [[(0,false),(i,true)],[(0,true),(i,false)]]

def compressed (n : Nat) : CNF Nat :=
  (List.range (n-2)).flatMap equalRows ++ nae (0,true) (n-2,false) (n-1,false)

theorem compressed_eval {n : Nat} (size : 3 ≤ n) (a : Nat → Bool) :
    (compressed n).eval a = (dense n).eval a := by
  have eqRow (i : Nat) : (equalRows i).eval a = true ↔ a i = a 0 := by
    cases first : a 0 <;> cases own : a i <;>
      simp [equalRows,first,own,CNF.eval_cons,Clause.eval_cons,Literal.eval]
  have frame : CNF.eval a ((List.range (n-2)).flatMap equalRows) = true ↔
      ∀ i < n-2,a i = a 0 := by
    simp only [CNF.eval_eq_true_iff]
    constructor
    · intro all i hi
      apply (eqRow i).mp
      exact (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
        all r (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hr⟩))
    · intro all r hr
      obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp hr
      exact (CNF.eval_eq_true_iff ..).mp ((eqRow _).mpr (all i (List.mem_range.mp hi))) r inside
  rw [Bool.eq_iff_iff,dense_symbolic size,compressed,CNF.eval_append,Bool.and_eq_true,frame,nae_eval]
  simp [Literal.eval]

theorem compressed_count (n : Nat) : (compressed n).length = 2*(n-2)+2 := by
  simp [compressed,equalRows,nae,List.length_flatMap,List.map_const',Nat.mul_comm]

def denseWitness (n i : Nat) : Witness := ((0,true),(i,true),(n-2,true),(n-1,true))

theorem dense_witness {n i : Nat} (start : 0 < i) (inside : i < n-2) :
    valid (dense n) (denseWitness n i) = true := by
  apply valid_exact.mpr
  refine ⟨by simpa [denseWitness] using Nat.ne_of_lt start,?_⟩
  have first := dense_row (n := n) start inside (by omega)
  have second := dense_row (n := n) (k := n-1) start (by omega) (by omega)
  have third := dense_row (n := n) (k := n-1) inside (by omega) (by omega)
  intro r hr
  have h : r ∈ dense n := by
    simp only [motif,denseWitness,neg,Bool.not_true,List.mem_append] at hr
    rcases hr with (h | h) | h
    · exact first h
    · exact second h
    · exact third h
  exact ⟨r,h,by simp [sameRow,List.all_eq_true]⟩

theorem dense_recognizes {n i : Nat} (start : 0 < i) (inside : i < n-2) :
    denseWitness n i ∈ proposals (dense n) := by
  have anchor : (0,true) ∈ alternatives (dense n) :=
    ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr (valid_names (dense_witness start inside)).1)
  have seedRow : [(i,true),(n-2,false),(n-1,false)] ∈ dense n :=
    dense_row (k := n-1) inside (by omega) (by omega) (by simp [nae])
  have seedFound : (denseWitness n i).2 ∈ (dense n).flatMap seeds :=
    List.mem_flatMap.mpr ⟨_,seedRow,by simp [seeds,denseWitness,neg]⟩
  exact List.mem_flatMap.mpr ⟨_,seedFound,List.mem_map_of_mem anchor⟩

theorem dense_has_step {n : Nat} (size : 4 ≤ n) :
    ∃ w,pick (dense n) = some w := by
  cases found : pick (dense n) with
  | some w => exact ⟨w,rfl⟩
  | none =>
    have present := dense_recognizes (n := n) (i := 1) (by omega) (by omega)
    have impossible := pick_none found present
    rw [dense_witness (n := n) (i := 1) (by omega) (by omega)] at impossible
    cases impossible

private theorem dense_var_lt {n v : Nat} (used : v ∈ (dense n).vars) : v < n := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨i,j,k,ij,jk,kn,h⟩ := dense_row_origin hr
  simp only [nae,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp [neg] at hl <;> omega

private theorem shared_row {n x y : Nat} (size : 3 ≤ n) (xn : x < n) (yn : y < n) (xy : x ≠ y) :
    ∃ r ∈ dense n, x ∈ r.map Prod.fst ∧ y ∈ r.map Prod.fst := by
  let z := if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2
  have apart : z < n ∧ x ≠ z ∧ y ≠ z := by
    unfold z
    split
    · omega
    split <;> omega
  have sorted (i j k : Nat) (ij : i < j) (jk : j < k) (kn : k < n)
      (hx : x = i ∨ x = j ∨ x = k) (hy : y = i ∨ y = j ∨ y = k) :
      ∃ r ∈ dense n,x ∈ r.map Prod.fst ∧ y ∈ r.map Prod.fst := by
    exact ⟨[(i,true),(j,false),(k,false)],dense_row ij jk kn (by simp [nae]),
      by simpa using hx,by simpa using hy⟩
  by_cases head : x < y
  · by_cases low : z < x
    · exact sorted z x y low head yn (by simp) (by simp)
    · by_cases mid : z < y
      · exact sorted x z y (by omega) mid yn (by simp) (by simp)
      · exact sorted x y z head (by omega) apart.1 (by simp) (by simp)
  · by_cases low : z < y
    · exact sorted z y x low (by omega) xn (by simp) (by simp)
    · by_cases mid : z < x
      · exact sorted y z x (by omega) mid xn (by simp) (by simp)
      · exact sorted y x z (by omega) (by omega) apart.1 (by simp) (by simp)

theorem dense_boundaries {n : Nat} (size : 3 ≤ n) {p : Nat × Nat}
    (used : p ∈ PairProjection.OneBoundary.pairs (dense n)) :
    n ≤ (PairProjection.OneBoundary.boundary (dense n,p)).length + 2 := by
  have left := dense_var_lt (PairProjection.OneBoundary.mem_pairs.mp used).1
  have covers : List.range n ⊆ p.1 :: p.2 :: PairProjection.OneBoundary.boundary (dense n,p) := by
    intro v hv
    by_cases first : v = p.1
    · simp [first]
    by_cases second : v = p.2
    · simp [second]
    obtain ⟨r,hr,hp,hv'⟩ := shared_row size left (List.mem_range.mp hv) (Ne.symm first)
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp hp
    have touched : touches p r = true := List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    have occurs : v ∈ (localRows (dense n,p)).vars := by
      obtain ⟨s,hs,id⟩ := List.mem_map.mp hv'
      exact CNF.mem_vars.mpr ⟨r,List.mem_filter.mpr ⟨hr,touched⟩,s.2,by simpa [← id] using hs⟩
    have visible := PairProjection.OneBoundary.mem_boundary.mpr ⟨occurs,first,second⟩
    simp [visible]
  have measure := List.nodup_range.length_le_of_subset covers
  simpa [Nat.add_assoc] using measure

theorem dense_stalls_four {n : Nat} (size : 7 ≤ n) :
    PairProjection.FourBoundary.next (dense n) = none := by
  cases h : PairProjection.FourBoundary.next (dense n) with
  | none => rfl
  | some out =>
    obtain ⟨p,hp,hit⟩ := PairProjection.FourBoundary.next_some h
    have many := dense_boundaries (by omega) hp
    obtain ⟨_,read,_⟩ := Option.map_eq_some_iff.mp hit
    rcases shape : PairProjection.OneBoundary.boundary (dense n,p) with _ |
      ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,tail⟩⟩⟩⟩⟩
    all_goals
      first
      | simp [shape] at many; omega
      | simp [PairProjection.FourBoundary.summary,PairProjection.FourBoundary.summaryOn,
          PairProjection.ThreeBoundary.summaryOn,PairProjection.TwoBoundary.summaryOn,
          PairProjection.OneBoundary.summaryOn,shape] at read

end CanonicalResidual.LiteralSelector.NAEMotif
