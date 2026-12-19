import ResidualSemanticSupportBalancedBatches

namespace CanonicalResidual.SemanticSupport

open Cslib Cslib.Logic.PL Finset

theorem expander_matched_width (n k : Nat) (atLeastTwo : 2 ≤ k) (within : k ≤ n)
    (charge : Fin n → Bool) (odd : parityOn univ charge=true) :
    let g := RotationMap.expander (Fin n)
    let f := (CNF.tseitinFormula g.edgeEnds charge).to3CNF
    ¬f.Satisfiable ∧ (∀ r∈f,r.length≤3) ∧
    Derivation (ClauseInputs f) k (offeredWidth n k 120) (parityFact ∅ true) ∧
    k*offeredWidth n k 120≤240*n ∧
    (∀ w (p : Fact (SplitName g.edges)), Derivation (ClauseInputs f) k w p → (∀ a, ¬p.holds a) →
      n≤(k+1)*max 1 (720000*w)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (atLeastTwo.trans within)
  let g := RotationMap.expander (Fin n)
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph g.edgeEnds).Connected := by
    rw [g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  have degree (v : Fin n) : (Multigraph.incidence g.edgeEnds v).card≤120 := by
    simpa using g.card_incidence_edgeEnds_le v
  have npos : 0<Fintype.card (Fin n) := by simp; omega
  have proof := split_budget_pair connected (scaled_expander g lower) atLeastTwo npos (by decide) degree odd
  refine ⟨?_,fun r hr => CNF.length_le_three_of_mem_to3CNF hr,?_,offered_product_bound within (by decide),?_⟩
  · exact fun model => CNF.not_satisfiable_tseitinFormula (ends := g.edgeEnds) odd
      ((CNF.satisfiable_to3CNF _).mp model)
  · simpa only [Fintype.card_fin] using proof.1
  · intro w p derived denies
    have bound := proof.2 w p derived denies
    have price : 6000*(w*120)=720000*w := by ring
    simpa only [Fintype.card_fin,price] using bound

theorem graph_even_control {n k : Nat} (two : 2≤k) (within : k≤n) :
    let g := RotationMap.expander (Fin n)
    let charge : Fin n → Bool := fun _ => false
    let f := (CNF.tseitinFormula g.edgeEnds charge).to3CNF
    f.Satisfiable ∧
      Derivation (ClauseInputs f) k (offeredWidth n k 120) (parityFact ∅ false) := by
  let g := RotationMap.expander (Fin n)
  let charge : Fin n → Bool := fun _ => false
  have degree (v : Fin n) : (Multigraph.incidence g.edgeEnds v).card≤120 := by
    simpa using g.card_incidence_edgeEnds_le v
  have npos : 0<Fintype.card (Fin n) := by simp; omega
  have even : parityOn univ charge=false := by simp [charge,parityOn]
  have yes : (CNF.tseitinFormula g.edgeEnds charge).Satisfiable := by
    refine ⟨fun _ => false,(CNF.eval_tseitinFormula_eq_true_iff _).mpr ?_⟩
    intro v
    simp [charge,parityOn]
  refine ⟨(CNF.satisfiable_to3CNF _).mpr yes,?_⟩
  simpa only [even,Fintype.card_fin] using
    batch_upper_at_ceiling (ends := g.edgeEnds) (charge := charge) two npos degree

end CanonicalResidual.SemanticSupport
