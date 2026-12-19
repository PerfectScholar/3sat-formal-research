import ResidualSemanticSupportTseitin
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence

namespace CanonicalResidual.SemanticSupport

open Cslib Cslib.Logic.PL Finset

private theorem scaled_small {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (g : RotationMap V D) (lower : (1:ℝ)/6000≤g.edgeExpansion) {s : Finset V}
    (small : 2*s.card≤Fintype.card V) : s.card≤6000*(Multigraph.edgeCut g.edgeEnds s).card := by
  have limit := g.edgeExpansion_mul_card_le small
  rw [← g.card_edgeCut_edgeEnds] at limit
  have scale := (mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg s.card)).trans limit
  have conclusion : (s.card:ℝ) ≤ 6000*((Multigraph.edgeCut g.edgeEnds s).card:ℕ) := by linarith
  exact_mod_cast conclusion

theorem scaled_expander {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (g : RotationMap V D) (lower : (1:ℝ)/6000≤g.edgeExpansion) :
    ScaledExpansion (Multigraph.edgeCut g.edgeEnds) 6000 := by
  intro s
  by_cases small : 2*s.card≤Fintype.card V
  · exact (min_le_left ..).trans (scaled_small g lower small)
  · have count := card_add_card_compl s
    have other : 2*(sᶜ).card≤Fintype.card V := by omega
    have fits := scaled_small g lower other
    rw [Multigraph.edgeCut_compl] at fits
    exact (min_le_right ..).trans ((show Fintype.card V-s.card=(sᶜ).card by omega).le.trans fits)

theorem ternary_size_bound {E : Type*} {f : CNF E} {degree : Nat} (positive : 1≤degree)
    (small : ∀ r∈f,r.length≤degree) : f.to3CNF.length≤f.length*degree := by
  rw [CNF.length_to3CNF]
  simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id] using
    (List.sum_le_length_nsmul (f.map fun r => max 1 (r.length-2)) degree (by
      intro n hn
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
      exact max_le positive ((Nat.sub_le ..).trans (small r hr))))

private def charged {n : Nat} (root : Fin n) (v : Fin n) : Bool := decide (v=root)

theorem exists_ternary_pair (n : Nat) (hn : 2≤n) :
    ∃ m≤120*n, ∃ bad good : CNF (Fin m ⊕ (Nat × Nat)),
      ¬bad.Satisfiable ∧ good.Satisfiable ∧
      (∀ r∈bad++good,r.length≤3) ∧
      bad.length≤n*2^120*120 ∧ good.length≤n*2^120*120 ∧
      (∀ k w (p : Fact (Fin m ⊕ (Nat × Nat))),
        Derivation (ClauseInputs bad) k w p → (∀ a, ¬p.holds a) →
        n≤(k+1)*max 1 (720000*w)) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  set g := RotationMap.expander (Fin n)
  let m := Fintype.card g.edges
  let reindex : Fin m ≃ g.edges := (Fintype.equivFin g.edges).symm
  let ends := g.edgeEnds ∘ reindex
  have edgeCount : m≤120*n := by
    change Fintype.card g.edges≤120*n
    rw [Fintype.card_coe,mul_comm]
    simpa using g.card_edges_le
  have deg (v : Fin n) : (Multigraph.incidence ends v).card≤120 := by
    change (Multigraph.incidence (g.edgeEnds ∘ reindex) v).card ≤ 120
    rw [Multigraph.card_incidence_comp]
    simpa using g.card_incidence_edgeEnds_le v
  have lower : (1:ℝ)/6000≤g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph ends).Connected := by
    change (Multigraph.toSimpleGraph (g.edgeEnds ∘ reindex)).Connected
    rw [Multigraph.toSimpleGraph_comp,g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  have adequate : ScaledExpansion (Multigraph.edgeCut ends) 6000 := by
    intro s
    change min s.card (Fintype.card (Fin n)-s.card) ≤ 6000*(Multigraph.edgeCut (g.edgeEnds ∘ reindex) s).card
    rw [Multigraph.card_edgeCut_comp]
    exact scaled_expander g lower s
  let badCharge : Fin n → Bool := charged 0
  let goodCharge : Fin n → Bool := fun _ => false
  let bad := (CNF.tseitinFormula ends badCharge).to3CNF
  let good := (CNF.tseitinFormula ends goodCharge).to3CNF
  have size (charge : Fin n → Bool) : (CNF.tseitinFormula ends charge).to3CNF.length≤n*2^120*120 := by
    have orig := CNF.length_tseitinFormula_le (χ := charge) deg
    simp only [Fintype.card_fin] at orig
    exact (ternary_size_bound (by decide) (fun _ hr => CNF.length_le_of_mem_tseitinFormula deg hr)).trans
      (Nat.mul_le_mul_right 120 orig)
  refine ⟨m,edgeCount,bad,good,?_,?_,?_,size badCharge,size goodCharge,?_⟩
  · intro model
    have odd : parityOn univ badCharge=true := by simp [badCharge,charged,parityOn,filter_eq']
    exact CNF.not_satisfiable_tseitinFormula (ends := ends) odd ((CNF.satisfiable_to3CNF _).mp model)
  · apply (CNF.satisfiable_to3CNF _).mpr
    exact (CNF.satisfiable_tseitinFormula_iff connected).mpr (by simp [goodCharge,parityOn])
  · intro r hr
    rcases List.mem_append.mp hr with hb | hg
    · exact CNF.length_le_three_of_mem_to3CNF hb
    · exact CNF.length_le_three_of_mem_to3CNF hg
  · intro k w p proof empty
    have bound := split_budget connected adequate (by decide) deg proof empty
    have price : 6000*(w*120)=720000*w := by ring
    simpa only [Fintype.card_fin,price] using bound

theorem bounded_reuse_incomplete (fanIn width : Nat) :
    ∃ m : Nat, ∃ f : CNF (Fin m ⊕ (Nat × Nat)),
      (∀ r∈f,r.length≤3) ∧ ¬f.Satisfiable ∧
      ∀ p, Derivation (ClauseInputs f) fanIn width p → ∃ a, p.holds a := by
  classical
  let limit := (fanIn+1)*max 1 (720000*width)
  obtain ⟨m,_,f,g,bad,_,widths,_,_,bound⟩ := exists_ternary_pair (limit+2) (by omega)
  refine ⟨m,f,fun r hr => widths r (List.mem_append_left g hr),bad,fun p proof => ?_⟩
  by_contra! impossible
  have contradiction_ := bound fanIn width p proof impossible
  change limit+2≤limit at contradiction_
  omega

end CanonicalResidual.SemanticSupport
