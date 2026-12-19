import CslibFrontier.Foundations.Probability.Combinatorics.BinomialRandomGraph.Basic
import CslibFrontier.Foundations.MeasureTheory.Constructions.SimpleGraph
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sym

namespace CanonicalResidual.HighGirthAlteration

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 550000

def cycleSize (i : Fin 18) := i.val+3

def shortCopies {n : Nat} (G : SimpleGraph (Fin n)) : Nat :=
  ∑ i : Fin 18,G.labelledCopyCount (SimpleGraph.cycleGraph (cycleSize i))

private theorem cycle_edge_count (i : Fin 18) :
    (SimpleGraph.cycleGraph (cycleSize i)).edgeFinset.card = cycleSize i := by
  have total := (SimpleGraph.cycleGraph (cycleSize i)).sum_degrees_eq_twice_card_edges
  have degrees : (∑ v, (SimpleGraph.cycleGraph (cycleSize i)).degree v) = cycleSize i * 2 := by
    calc
      _ = ∑ _ : Fin (cycleSize i), (2 : Nat) := by
        apply Finset.sum_congr rfl
        intro v _
        exact @SimpleGraph.cycleGraph_degree_three_le i.val v
      _ = _ := by simp
  rw [degrees] at total
  omega

theorem expected_short_copies (n : Nat) (p : I) :
    ∫ G, (shortCopies G : ℝ) ∂(SimpleGraph.binomialRandom (Fin n) p) ≤
      ∑ i : Fin 18, ((n : ℝ)*(p : ℝ)) ^ cycleSize i := by
  classical
  simp only [shortCopies,Nat.cast_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_le_sum
    intro i _
    rw [SimpleGraph.integral_labelledCopyCount,Fintype.card_fin,Fintype.card_fin,cycle_edge_count,mul_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n (cycleSize i))
      (pow_nonneg p.property.1 _)
  · intro i _
    exact Integrable.of_finite

def internalPairs {n : Nat} (s : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  s.sym2.filter (fun e => ¬ e.IsDiag)

theorem internal_pairs_card {n : Nat} (s : Finset (Fin n)) :
    (internalPairs s).card = s.card.choose 2 := by
  classical
  have eq : internalPairs s = s.sym2 \ s.image Sym2.diag := by
    ext e
    simp only [internalPairs,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_image,Finset.mem_sym2_iff]
    refine ⟨fun ⟨live,proper⟩ => ⟨live,fun ⟨u,_,same⟩ => proper (same ▸ Sym2.diag_isDiag u)⟩,
      fun ⟨live,notDiag⟩ => ⟨live,fun bad => ?_⟩⟩
    induction e using Sym2.ind with
    | h u v =>
      obtain rfl := Sym2.mk_isDiag_iff.mp bad
      exact notDiag ⟨u,live u (by simp),rfl⟩
  have subset : s.image Sym2.diag ⊆ s.sym2 := by
    intro e used
    obtain ⟨a,live,rfl⟩ := Finset.mem_image.mp used
    exact Finset.diag_mem_sym2_iff.mpr live
  have injective : Function.Injective (Sym2.diag : Fin n → Sym2 (Fin n)) := by
    intro a b equal
    simpa [Sym2.diag,Sym2.eq_iff] using equal
  rw [eq,Finset.card_sdiff_of_subset subset,Finset.card_sym2,Finset.card_image_of_injective _ injective,
    Nat.choose_succ_succ s.card 1,Nat.choose_one_right]
  change s.card + s.card.choose 2 - s.card = s.card.choose 2
  omega

def IndependentSet {n : Nat} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : Prop :=
  Disjoint (↑(internalPairs s) : Set (Sym2 (Fin n))) G.edgeSet

def hasLargeIndependent {n : Nat} (G : SimpleGraph (Fin n)) (k : Nat) : Prop :=
  ∃ s : Finset (Fin n), s.card = k ∧ IndependentSet G s

theorem independent_probability (n k : Nat) (p : I) :
    (SimpleGraph.binomialRandom (Fin n) p).real {G | hasLargeIndependent G k} ≤
      (2 : ℝ)^n * (1-(p : ℝ)) ^ k.choose 2 := by
  classical
  let choices := (Finset.univ : Finset (Fin n)).powersetCard k
  have exactEvent : {G : SimpleGraph (Fin n) | hasLargeIndependent G k} =
      ⋃ s ∈ choices,{G | IndependentSet G s} := by
    ext G
    simp [choices,hasLargeIndependent,Finset.mem_powersetCard]
  rw [exactEvent]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have point (s : Finset (Fin n)) (used : s ∈ choices) :
      (SimpleGraph.binomialRandom (Fin n) p).real {G | IndependentSet G s} = (1-(p : ℝ)) ^ k.choose 2 := by
    unfold IndependentSet
    rw [SimpleGraph.binomialRandom_real_disjoint_edgeSet,internal_pairs_card,(Finset.mem_powersetCard.mp used).2]
    exact fun e inside => (Finset.mem_filter.mp inside).2
  have cap : choices.card ≤ 2^n := by
    have sub : choices ⊆ (Finset.univ : Finset (Fin n)).powerset :=
      fun _ h => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp h).1
    simpa using Finset.card_le_card sub
  calc
    (∑ s ∈ choices, (SimpleGraph.binomialRandom (Fin n) p).real {G | IndependentSet G s}) =
        (choices.card : ℝ) * (1-(p : ℝ)) ^ k.choose 2 := by
      rw [Finset.sum_congr rfl point,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (pow_nonneg (sub_nonneg.mpr p.property.2) _)

theorem sample_with_few_short_cycles (n k : Nat) (p : I)
    (positive : 0 < n)
    (cycleBound : (∑ i : Fin 18, ((n : ℝ)*(p : ℝ)) ^ cycleSize i) < (n : ℝ)/8)
    (independentBound : (2 : ℝ)^n * (1-(p : ℝ)) ^ k.choose 2 < 1/4) :
    ∃ G : SimpleGraph (Fin n), (shortCopies G : ℝ) < (n : ℝ)/2 ∧ ¬ hasLargeIndependent G k := by
  classical
  let μ := SimpleGraph.binomialRandom (Fin n) p
  let many := {G : SimpleGraph (Fin n) | (n : ℝ)/2 ≤ (shortCopies G : ℝ)}
  let independent := {G : SimpleGraph (Fin n) | hasLargeIndependent G k}
  have probabilityMany : μ.real many < 1/4 := by
    have bound := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun G => (shortCopies G : ℝ)) (ae_of_all _ fun _ => by positivity) Integrable.of_finite ((n : ℝ)/2)
    have expectation := (expected_short_copies n p).trans_lt cycleBound
    change (n : ℝ)/2 * μ.real many ≤ ∫ G, (shortCopies G : ℝ) ∂μ at bound
    have pos : 0 < (n : ℝ) := by exact_mod_cast positive
    by_contra! h
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr h)]
  have probabilityIndependent : μ.real independent < 1/4 :=
    (independent_probability n k p).trans_lt independentBound
  by_contra! allBad
  have cover : many ∪ independent = Set.univ := by
    apply Set.eq_univ_of_forall
    intro G
    by_cases manyCopies : (n : ℝ)/2 ≤ (shortCopies G : ℝ)
    · exact Or.inl manyCopies
    · exact Or.inr (allBad G (lt_of_not_ge manyCopies))
  have tooMuch := measureReal_union_le (μ := μ) many independent
  rw [cover] at tooMuch
  have one : μ.real Set.univ = 1 := by simp [measureReal_def]
  linarith

private def cycleCopies {n : Nat} (G : SimpleGraph (Fin n)) (i : Fin 18) :
    Finset ((SimpleGraph.cycleGraph (cycleSize i)).Copy G) := by
  classical
  exact Finset.univ

private theorem mem_cycleCopies {n : Nat} {G : SimpleGraph (Fin n)} {i : Fin 18}
    (f : (SimpleGraph.cycleGraph (cycleSize i)).Copy G) : f ∈ cycleCopies G i := by
  classical
  exact Finset.mem_univ _

private def zeroVertex (i : Fin 18) : Fin (cycleSize i) := ⟨0,by simp [cycleSize]⟩

private def removed {n : Nat} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin 18)).biUnion (fun i => (cycleCopies G i).image (fun f => f (zeroVertex i)))

def remaining {n : Nat} (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  Finset.univ \ removed G

theorem removed_card {n : Nat} (G : SimpleGraph (Fin n)) : (removed G).card ≤ shortCopies G := by
  classical
  apply Finset.card_biUnion_le.trans
  unfold shortCopies
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ (cycleCopies G i).card := Finset.card_image_le
    _ = _ := by simp only [cycleCopies,Finset.card_univ,SimpleGraph.labelledCopyCount,Fintype.card_eq_nat_card]

theorem remaining_large {n : Nat} {G : SimpleGraph (Fin n)} (few : (shortCopies G : ℝ) < (n : ℝ)/2) :
    n < 2*(remaining G).card := by
  have cut := removed_card G
  have fewNat : 2*shortCopies G < n := by
    have h : (2 : ℝ)*(shortCopies G : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h
  have exactLeft : (remaining G).card = n-(removed G).card := by
    simp [remaining,Finset.card_sdiff_of_subset,Finset.subset_univ]
  omega

theorem remaining_long_cycles {n : Nat} (G : SimpleGraph (Fin n)) :
    ∀ x (w : (G.induce (↑(remaining G) : Set (Fin n))).Walk x x), w.IsCycle → 20 < w.length := by
  classical
  intro x w cycle
  by_contra! small
  have minLength := cycle.three_le_length
  let i : Fin 18 := ⟨w.length-3,by omega⟩
  have len : w.length = cycleSize i := by simp only [i,cycleSize]; omega
  obtain ⟨copy⟩ := (SimpleGraph.cycleGraph_isContained_iff (n := cycleSize i) (by unfold cycleSize; omega)).mpr
    ⟨x,w,cycle,len⟩
  let inG := (SimpleGraph.Embedding.induce (↑(remaining G) : Set (Fin n))).toCopy.comp copy
  have blockedByCopy : inG (zeroVertex i) ∈ (cycleCopies G i).image (fun f => f (zeroVertex i)) :=
    Finset.mem_image_of_mem _ (mem_cycleCopies inG)
  have missing : inG (zeroVertex i) ∈ removed G := by
    rw [removed,Finset.mem_biUnion]
    exact ⟨i,Finset.mem_univ i,blockedByCopy⟩
  have stays : (copy (zeroVertex i)).val ∈ remaining G := (copy (zeroVertex i)).property
  exact (Finset.mem_sdiff.mp stays).2 missing

end

end CanonicalResidual.HighGirthAlteration
