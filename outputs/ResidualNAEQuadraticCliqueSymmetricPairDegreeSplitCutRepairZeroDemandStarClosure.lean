import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangle

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.ZeroDemand

namespace StarClosure

open scoped BigOperators

set_option maxHeartbeats 2500000

def weightSum (vs : Finset Nat) (w : Nat → Nat) : Nat := ∑ v ∈ vs, w v

def starCut (vs : Finset Nat) (w : Nat → Nat) (s : Finset Nat) : Nat :=
  min (weightSum s w) (weightSum (vs \ s) w)

def pairCut (vs : Finset Nat) (e : Nat → Nat → Nat) (s : Finset Nat) : Nat :=
  ∑ v ∈ s, ∑ u ∈ vs \ s, e v u

def Exact (vs : Finset Nat) (w : Nat → Nat) (scale : Nat) (e : Nat → Nat → Nat) : Prop :=
  (∀ a b, e a b = e b a) ∧ ∀ s ⊆ vs, pairCut vs e s = scale*starCut vs w s

private theorem sums_split {vs s : Finset Nat} {w : Nat → Nat} (inside : s ⊆ vs) :
    weightSum (vs \ s) w+weightSum s w = weightSum vs w :=
  Finset.sum_sdiff inside

private theorem singleton_star {vs : Finset Nat} {w : Nat → Nat} {i : Nat}
    (hi : i ∈ vs) (small : 2*w i ≤ weightSum vs w) : starCut vs w {i} = w i := by
  have sum := sums_split (w := w) (Finset.singleton_subset_iff.mpr hi)
  unfold starCut
  have h : weightSum {i} w = w i := by simp [weightSum]
  rw [h] at sum ⊢
  exact min_eq_left (by omega)

private theorem pair_star {vs : Finset Nat} {w : Nat → Nat} {i j : Nat}
    (hi : i ∈ vs) (hj : j ∈ vs) (distinct : i ≠ j) :
    starCut vs w {i,j} = min (w i+w j) (weightSum vs w-(w i+w j)) := by
  have sub : ({i,j} : Finset Nat) ⊆ vs := by simp [Finset.insert_subset_iff,hi,hj]
  have sum := sums_split (w := w) sub
  have two : weightSum {i,j} w = w i+w j := by simp [weightSum,distinct]
  rw [two] at sum
  unfold starCut
  rw [two,show weightSum (vs \ {i,j}) w = weightSum vs w-(w i+w j) by omega]

private theorem singleton_pair (vs : Finset Nat) (e : Nat → Nat → Nat) (i : Nat) :
    pairCut vs e {i} = ∑ u ∈ vs.erase i, e i u := by
  simp [pairCut,Finset.sdiff_singleton_eq_erase]

private theorem pair_identity {vs : Finset Nat} {e : Nat → Nat → Nat} {i j : Nat}
    (hi : i ∈ vs) (hj : j ∈ vs) (distinct : i ≠ j) (symm : ∀ a b, e a b = e b a) :
    pairCut vs e {i}+pairCut vs e {j} = pairCut vs e {i,j}+2*e i j := by
  let rest := (vs.erase i).erase j
  have set : vs \ ({i,j} : Finset Nat) = rest := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase,rest,not_or]
    tauto
  have memj : j ∈ vs.erase i := Finset.mem_erase.mpr ⟨distinct.symm,hj⟩
  have memi : i ∈ vs.erase j := Finset.mem_erase.mpr ⟨distinct,hi⟩
  have one := Finset.sum_erase_add (vs.erase i) (e i) memj
  have two := Finset.sum_erase_add (vs.erase j) (e j) memi
  have swap : (vs.erase j).erase i = rest := by
    ext x
    simp only [Finset.mem_erase,rest]
    tauto
  rw [swap] at two
  change (∑ u ∈ rest,e i u)+e i j = _ at one
  change (∑ u ∈ rest,e j u)+e j i = _ at two
  rw [symm j i] at two
  rw [singleton_pair,singleton_pair,← one,← two]
  simp only [pairCut,set,Finset.sum_insert (by simp [distinct] : i ∉ ({j} : Finset Nat)),Finset.sum_singleton]
  omega

private theorem positive_pair_large {vs : Finset Nat} {w : Nat → Nat} {scale : Nat} {e : Nat → Nat → Nat}
    (exactly : Exact vs w scale e) {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (distinct : i ≠ j)
    (small : ∀ v ∈ vs, 2*w v < weightSum vs w) (positive : 0 < e i j) :
    weightSum vs w < 2*(w i+w j) := by
  by_contra h
  have sub : ({i,j} : Finset Nat) ⊆ vs := by simp [Finset.insert_subset_iff,hi,hj]
  have identity := pair_identity hi hj distinct exactly.1
  rw [exactly.2 _ (Finset.singleton_subset_iff.mpr hi),exactly.2 _ (Finset.singleton_subset_iff.mpr hj),
    exactly.2 _ sub,singleton_star hi (by have := small i hi; omega),
    singleton_star hj (by have := small j hj; omega),pair_star hi hj distinct] at identity
  have bound : w i+w j ≤ weightSum vs w-(w i+w j) := by omega
  rw [min_eq_left bound,Nat.mul_add] at identity
  omega

private theorem least_has_one_neighbor {vs : Finset Nat} {w : Nat → Nat} {scale : Nat} {e : Nat → Nat → Nat}
    (exactly : Exact vs w scale e) (many : 4 ≤ vs.card) (small : ∀ v ∈ vs, 2*w v < weightSum vs w)
    {i j k : Nat} (hi : i ∈ vs) (hj : j ∈ vs.erase i) (hk : k ∈ vs.erase i)
    (least : ∀ v ∈ vs, w i ≤ w v) (pj : 0 < e i j) (pk : 0 < e i k) : j = k := by
  by_contra apart
  have jInfo := Finset.mem_erase.mp hj
  have kInfo := Finset.mem_erase.mp hk
  have size : ({i,j,k} : Finset Nat).card = 3 := by simp [jInfo.1.symm,kInfo.1.symm,apart]
  obtain ⟨z,hz,away⟩ := Finset.exists_mem_notMem_of_card_lt_card (show ({i,j,k} : Finset Nat).card < vs.card by omega)
  have ne : z ≠ i ∧ z ≠ j ∧ z ≠ k := by simpa using away
  have sub : ({i,j,k,z} : Finset Nat) ⊆ vs := by simp [Finset.insert_subset_iff,hi,jInfo.2,kInfo.2,hz]
  have total : weightSum {i,j,k,z} w ≤ weightSum vs w := Finset.sum_le_sum_of_subset sub
  have four : weightSum {i,j,k,z} w = w i+w j+w k+w z := by
    simp [weightSum,jInfo.1.symm,kInfo.1.symm,apart,ne.1.symm,ne.2.1.symm,ne.2.2.symm,add_assoc]
  rw [four] at total
  have minSize := least z hz
  have big₁ := positive_pair_large exactly hi jInfo.2 jInfo.1.symm small pj
  have big₂ := positive_pair_large exactly hi kInfo.2 kInfo.1.symm small pk
  omega

theorem balanced_star_impossible {vs : Finset Nat} {w : Nat → Nat} {scale : Nat} {e : Nat → Nat → Nat}
    (many : 4 ≤ vs.card) (positive : ∀ v ∈ vs, 0 < w v) (scalePos : 0 < scale)
    (small : ∀ v ∈ vs, 2*w v < weightSum vs w) : ¬ Exact vs w scale e := by
  intro exactly
  have nonempty : vs.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi,least⟩ := Finset.exists_min_image vs w nonempty
  have mass := exactly.2 {i} (Finset.singleton_subset_iff.mpr hi)
  rw [singleton_pair,singleton_star hi (by have := small i hi; omega)] at mass
  have some : ∃ j ∈ vs.erase i, 0 < e i j := by
    by_contra none
    have all : ∀ j ∈ vs.erase i, e i j = 0 := by
      intro j hj
      by_contra h
      exact none ⟨j,hj,Nat.pos_of_ne_zero h⟩
    have sum : (∑ j ∈ vs.erase i,e i j) = 0 := Finset.sum_eq_zero all
    rw [sum] at mass
    have pos := Nat.mul_pos scalePos (positive i hi)
    omega
  obtain ⟨j,hj,pos⟩ := some
  have one : (∑ u ∈ vs.erase i, e i u) = e i j := by
    apply Finset.sum_eq_single_of_mem j hj
    intro k hk distinct
    by_contra nz
    have eq := least_has_one_neighbor exactly many small hi hj hk least pos (Nat.pos_of_ne_zero nz)
    exact distinct eq.symm
  rw [one] at mass
  have ji := Finset.mem_erase.mp hj
  have sub : ({i,j} : Finset Nat) ⊆ vs := by simp [Finset.insert_subset_iff,hi,ji.2]
  have identity := pair_identity hi ji.2 ji.1.symm exactly.1
  rw [exactly.2 _ (Finset.singleton_subset_iff.mpr hi),exactly.2 _ (Finset.singleton_subset_iff.mpr ji.2),
    exactly.2 _ sub,singleton_star hi (by have := small i hi; omega),
    singleton_star ji.2 (by have := small j ji.2; omega),pair_star hi ji.2 ji.1.symm,mass] at identity
  have big := positive_pair_large exactly hi ji.2 ji.1.symm small pos
  have minEq : min (w i+w j) (weightSum vs w-(w i+w j)) =
      weightSum vs w-(w i+w j) := min_eq_right (by omega)
  rw [minEq] at identity
  have cancel : scale*(w i+w j) = scale*((weightSum vs w-(w i+w j))+2*w i) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm scale 2]
    exact identity
  have eq := Nat.eq_of_mul_eq_mul_left scalePos cancel
  have bound := small j ji.2
  omega

def dominantEdges (w : Nat → Nat) (center : Nat) (scale : Nat) (a b : Nat) : Nat :=
  if a = center then scale*w b else if b = center then scale*w a else 0

theorem dominant_star_exact {vs : Finset Nat} {w : Nat → Nat} {center scale : Nat}
    (live : center ∈ vs) (dominates : weightSum vs w ≤ 2*w center) :
    Exact vs w scale (dominantEdges w center scale) := by
  constructor
  · intro a b
    by_cases ha : a = center <;> by_cases hb : b = center <;> simp [dominantEdges,ha,hb]
  · intro s inside
    have split := sums_split (w := w) inside
    by_cases hit : center ∈ s
    · have out : center ∉ vs \ s := by simp [hit]
      have sum : pairCut vs (dominantEdges w center scale) s = scale * weightSum (vs \ s) w := by
        unfold pairCut
        rw [Finset.sum_eq_single_of_mem center hit]
        · simp [dominantEdges,weightSum,Finset.mul_sum]
        · intro v hv away
          apply Finset.sum_eq_zero
          intro u hu
          simp [dominantEdges,away,show u ≠ center from fun eq => out (eq ▸ hu)]
      have anchor : w center ≤ weightSum s w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hit
      rw [sum,starCut,min_eq_right (by omega)]
    · have out : center ∈ vs \ s := by simp [live,hit]
      have sum : pairCut vs (dominantEdges w center scale) s = scale * weightSum s w := by
        unfold pairCut weightSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.sum_eq_single_of_mem center out]
        · simp [dominantEdges,show v ≠ center from fun eq => hit (eq ▸ hv)]
        · intro u hu away
          simp [dominantEdges,show v ≠ center from fun eq => hit (eq ▸ hv),away]
      have anchor : w center ≤ weightSum (vs \ s) w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) out
      rw [sum,starCut,min_eq_left (by omega)]

theorem large_star_pairwise_iff {vs : Finset Nat} {w : Nat → Nat} {scale : Nat}
    (many : 4 ≤ vs.card) (positive : ∀ v ∈ vs, 0 < w v) (scalePos : 0 < scale) :
    (∃ e, Exact vs w scale e) ↔ ∃ c ∈ vs, weightSum vs w ≤ 2*w c := by
  constructor
  · rintro ⟨e,exactly⟩
    by_contra fail
    have small (c : Nat) (hc : c ∈ vs) : 2*w c < weightSum vs w := by
      by_contra h
      exact fail ⟨c,hc,by omega⟩
    exact balanced_star_impossible many positive scalePos small exactly
  · rintro ⟨c,hc,big⟩
    exact ⟨dominantEdges w c scale,dominant_star_exact hc big⟩

#print axioms balanced_star_impossible
#print axioms dominant_star_exact
#print axioms large_star_pairwise_iff

end StarClosure
end ZeroDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
