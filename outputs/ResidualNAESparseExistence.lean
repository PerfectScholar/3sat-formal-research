import ResidualNAESparseDenseSample

/-! Delete one sampled index from every small dense configuration.
This uses finite averages in the alteration argument of Erdős and Hajnal,
"On chromatic number of graphs and set-systems", §13. -/
namespace CanonicalResidual.NAE.SparseConstruction

open FiniteAverage
open scoped BigOperators
open Finset

private def edge {n : Nat} (t : Triple n) : Finset Nat :=
  {t.1.val,t.2.1.val,t.2.2.val}

private theorem edge_card {n : Nat} {t : Triple n} (proper : Proper t) : (edge t).card = 3 := by
  have a : t.1.val ≠ t.2.1.val := fun e => proper.1 (Fin.ext e)
  have b : t.1.val ≠ t.2.2.val := fun e => proper.2.1 (Fin.ext e)
  have c : t.2.1.val ≠ t.2.2.val := fun e => proper.2.2 (Fin.ext e)
  simp [edge,Finset.card_insert_of_notMem,a,b,c]

private theorem slots_nonempty {n m cap : Nat} {f : Sample n m}
    (e : DenseEvent n m) (used : e ∈ badEvents cap f) : e.2.1.Nonempty := by
  obtain ⟨j,i,u⟩ := e
  have count := (mem_badEvents.mp used).2.1
  change i.card = j+1 at count
  change i.Nonempty
  exact Finset.card_pos.mp (by omega)

private theorem clean_sample {n m cap : Nat} (enough : 2*cap ≤ n) (positive : 0 < m)
    (f : Sample n m) (few : (badEvents cap f).card < n)
    (robust : ∀ color : Fin n → Bool, n < (hits f color).card) :
    ∃ edges : Hypergraph, ThreeUniform edges ∧ LargeUnions edges cap ∧ ¬ ∃ a, Coloring edges a := by
  classical
  let pick (e : DenseEvent n m) : Fin m :=
    if h : e.2.1.Nonempty then h.choose else ⟨0,positive⟩
  have pick_mem (e : DenseEvent n m) (used : e ∈ badEvents cap f) : pick e ∈ e.2.1 := by
    unfold pick
    rw [dite_eq_left (slots_nonempty e used)]
    exact (slots_nonempty e used).choose_spec
  let removed := (badEvents cap f).image pick
  have removedCount : removed.card < n := lt_of_le_of_lt Finset.card_image_le few
  let kept := ((univ : Finset (Fin m)) \ removed).filter (fun i => Proper (f i))
  let edges := kept.image (fun i => edge (f i))
  refine ⟨edges,?_,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact edge_card (Finset.mem_filter.mp hi).2
  · intro patch sub live bounded
    by_contra! compact
    let covered := patch.biUnion id
    let inside := (univ : Finset (Fin n)).filter (fun v => v.val ∈ covered)
    have coverBound : inside.card ≤ 2*patch.card := by
      have into : inside.image Fin.val ⊆ covered := by
        intro v hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      have size := Finset.card_le_card into
      rw [Finset.card_image_of_injective _ Fin.val_injective] at size
      change covered.card < 2*patch.card+1 at compact
      omega
    obtain ⟨cover,insideCover,_,coverSize⟩ := Finset.exists_subsuperset_card_eq
      (t := (univ : Finset (Fin n))) (Finset.subset_univ inside) coverBound
      (by rw [Finset.card_univ,Fintype.card_fin]; omega)
    let candidates := kept.filter (fun i => edge (f i) ∈ patch)
    have realizes : patch ⊆ candidates.image (fun i => edge (f i)) := by
      intro e he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (sub he)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩,rfl⟩
    have coveredMany : patch.card ≤ candidates.card :=
      (Finset.card_le_card realizes).trans Finset.card_image_le
    obtain ⟨indices,ic,iSize⟩ := Finset.exists_subset_card_eq coveredMany
    let j := patch.card - 1
    have pos : 0 < patch.card := Finset.card_pos.mpr live
    have count : j+1 = patch.card := by dsimp [j]; omega
    have event : (⟨j,(indices,cover)⟩ : DenseEvent n m) ∈ badEvents cap f := by
      apply mem_badEvents.mpr
      refine ⟨by dsimp [j]; omega,count.symm ▸ iSize,count.symm ▸ coverSize,?_⟩
      intro i hi
      have inPatch := (Finset.mem_filter.mp (ic hi)).2
      have names : ∀ v ∈ edge (f i), v ∈ covered :=
        fun v hv => Finset.mem_biUnion.mpr ⟨_,inPatch,hv⟩
      have takes (v : Fin n) (used : v.val ∈ edge (f i)) : v ∈ cover :=
        insideCover (Finset.mem_filter.mpr ⟨Finset.mem_univ _,names _ used⟩)
      exact ⟨takes _ (by simp [edge]),takes _ (by simp [edge]),takes _ (by simp [edge])⟩
    let bad : DenseEvent n m := ⟨j,(indices,cover)⟩
    have erased : pick bad ∈ removed := Finset.mem_image_of_mem pick event
    have present : pick bad ∈ indices := pick_mem bad event
    have keptIndex := (Finset.mem_filter.mp (ic present)).1
    have alive : pick bad ∉ removed := (Finset.mem_sdiff.mp (Finset.mem_filter.mp keptIndex).1).2
    exact alive erased
  · rintro ⟨a,model⟩
    let color (v : Fin n) := a v.val
    obtain ⟨i,hit,unused⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (removedCount.trans (robust color))
    have all := (Finset.mem_filter.mp hit).2
    have live : i ∈ kept :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,unused⟩,all.1⟩
    have e : edge (f i) ∈ edges := Finset.mem_image_of_mem _ live
    obtain ⟨x,hx,y,hy,on,off⟩ := model _ e
    have eq (z : Nat) (hz : z ∈ edge (f i)) : a z = color (f i).1 := by
      simp only [edge,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · rfl
      · exact all.2.1.symm
      · exact all.2.2.symm
    have impossible := on.symm.trans ((eq x hx).trans ((eq y hy).symm.trans off))
    cases impossible

/-- Finite three-uniform non-two-colorable hypergraphs with any fixed small-set expansion bound. -/
theorem exists_expanding_uncolorable (cap : Nat) :
    ∃ edges : Hypergraph, ThreeUniform edges ∧ LargeUnions edges cap ∧ ¬ ∃ a, Coloring edges a := by
  have nonneg := momentBound_nonneg cap
  obtain ⟨q,large⟩ := exists_nat_gt (4*momentBound cap + (cap : ℚ) + 1)
  have capQ : (cap : ℚ) < q := by linarith
  have capNat : cap < q := by exact_mod_cast capQ
  have posq : 0 < q := Nat.zero_le cap |>.trans_lt capNat
  let n := 6*q
  have posn : 0 < n := by dsimp [n]; omega
  have posm : 0 < trials n := by unfold trials; omega
  let _ : Nonempty (Sample n (trials n)) :=
    ⟨fun _ => (⟨0,posn⟩,⟨0,posn⟩,⟨0,posn⟩)⟩
  let score (f : Sample n (trials n)) : ℚ := ((badEvents cap f).card : ℚ)/(n : ℚ) + colorPenalty f
  have denom : (0 : ℚ) < (n : ℚ) := by exact_mod_cast posn
  have enough : momentBound cap / (n : ℚ) ≤ 1/4 := by
    rw [div_le_iff₀ denom]
    dsimp [n]
    push_cast
    have zero : (0:ℚ) ≤ (cap : ℚ) := by positivity
    linarith
  have mean : avg score < 1 := by
    unfold score
    rw [avg_add,avg_div]
    have sparse := (div_le_div_of_nonneg_right (avg_badEvents posn cap) denom.le).trans enough
    have colors := avg_colorPenalty posq
    linarith
  obtain ⟨f,small⟩ := exists_below mean
  have colorLower := colorPenalty_nonneg f
  have badLower : 0 ≤ ((badEvents cap f).card : ℚ)/(n : ℚ) := by positivity
  change ((badEvents cap f).card : ℚ)/(n : ℚ) + colorPenalty f < 1 at small
  have colorSmall : colorPenalty f < 1 := by linarith
  have badSmall : ((badEvents cap f).card : ℚ)/(n : ℚ) < 1 := by linarith
  rw [div_lt_iff₀ denom,one_mul] at badSmall
  exact clean_sample (by dsimp [n]; omega) posm f (by exact_mod_cast badSmall)
    (many_hits_of_smallPenalty colorSmall)

theorem small_patch_colorable {edges patch : Hypergraph} {cap : Nat} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges cap) (sub : patch ⊆ edges) (small : patch.card ≤ cap) :
    ∃ a, Coloring patch a := by
  obtain ⟨a,_,color⟩ := extend_coloring patch ∅ (fun _ => false)
    (fun e he => uniform e (sub he))
    (fun t ht live count => expands t (ht.trans sub) live (count.trans small))
    (by
      intro e he empty
      have count := Finset.card_le_card empty
      rw [uniform e (sub he),Finset.card_empty] at count
      omega)
    (Or.inl (by simp))
  exact ⟨a,color⟩

end CanonicalResidual.NAE.SparseConstruction

namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.NAE

theorem escaping_npComplete_unconditional : NPComplete encEscaping EscapingSAT := by
  obtain ⟨edges,uniform,expands,uncolorable⟩ := SparseConstruction.exists_expanding_uncolorable 10
  exact escaping_npComplete_of_expansion uniform expands uncolorable

theorem P_eq_NP_of_escaping_solver (ask : EscapingInput → Bool)
    (native : ComputableInPolyTime ask encEscaping encBool)
    (correct : ∀ f, ask f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  escaping_npComplete_unconditional.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨ask,native,fun f => (correct f).symm⟩) enc

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.NAEBarrier

namespace CanonicalResidual.NAE

open Cslib.Logic.PL Cslib.Complexity

theorem capFixed_npComplete_unconditional (cap : Nat) :
    NPComplete (encCapFixed cap) (CapFixedSAT cap) := by
  obtain ⟨edges,uniform,expands,uncolorable⟩ := SparseConstruction.exists_expanding_uncolorable (cap+2)
  exact capFixed_npComplete_of_expansion uniform expands uncolorable

end CanonicalResidual.NAE
