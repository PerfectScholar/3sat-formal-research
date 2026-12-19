import ResidualDenseSplitParity

/-! The original per-disjunction expander encoding also admits a native affine readout. -/
namespace CanonicalResidual.DenseHub

open Cslib Cslib.Logic.PL Cslib.Complexity Finset BitString DistinctSupports SemanticSupport
open DenseCore (complete HasTwoRoots)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

def finSplitLabel (m : Nat) : (Fin m ⊕ (Nat × Nat)) ↪ Nat :=
  ⟨Encodable.encode,Encodable.encode_injective⟩

private theorem fin_split_label_eq (m : Nat) :
    ((finSplitLabel m : (Fin m ⊕ (Nat × Nat)) → Nat)) = splitVarToNat ∘ Sum.map Fin.val id := by
  funext x
  rcases x with e | ⟨i,j⟩ <;> rfl

theorem named_split_formula {m : Nat} (s : CNF (Fin m)) :
    s.to3CNF.relabel (finSplitLabel m) = toThreeSAT (s.relabel Fin.val) := by
  rw [toThreeSAT,SplitRetag.split_relabel]
  simp only [CNF.relabel,List.map_map,Function.comp_def,SplitRetag.relabel_comp,fin_split_label_eq]

private theorem scramble_self (f : CNF Nat) :
    SplitAlign.Scrambled f (f.relabel (Function.Embedding.refl Nat)) := by
  refine ⟨f,List.Perm.refl _,?_⟩
  induction f with
  | nil => exact .nil
  | cons r f ih =>
    change List.Forall₂ List.Perm (r::f) (r.relabel id :: CNF.relabel (Function.Embedding.refl Nat) f)
    have relabelId : r.relabel id = r := by
      unfold Clause.relabel
      rw [show (Prod.map id id : Literal Nat → Literal Nat) = id from funext fun ⟨_,_⟩ => rfl]
      exact List.map_id r
    rw [relabelId]
    exact .cons (List.Perm.refl _) ih

private theorem roots_of_many {f : CNF Nat} (many : 1 < f.numVars) : HasTwoRoots f := by
  have count : 1 < f.distinctVars.toFinset.card := by
    rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars f),CNF.length_distinctVars]
    exact many
  obtain ⟨u,hu,v,hv,apart⟩ := Finset.one_lt_card.mp count
  exact ⟨u,List.mem_toFinset.mp hu,v,List.mem_toFinset.mp hv,apart⟩

theorem original_affine_expander (n : Nat) (large : 8640000 < n) (charge : Fin n → Bool)
    (odd : parityOn univ charge = true) :
    let g := RotationMap.expander (Fin n)
    let m := Fintype.card g.edges
    let ends := g.edgeEnds ∘ (Fintype.equivFin g.edges).symm
    let f := (CNF.tseitinFormula ends charge).to3CNF.relabel (finSplitLabel m)
    RowBound (complete f) 3 ∧ CompletePrimal (complete f) ∧
    (ThreePortEdges.boundary (TwoTerminal.localRows (complete f) (interior f)) (interior f)).toFinset = {0} ∧
    Probe.scan 2 ((complete f).restrict 0 false) = true ∧
    prepare (complete f) = (complete f).restrict 0 true ∧
    DenseRecovery.attemptSplitParity (complete f) = some false ∧
    (∀ {raw : CNF Nat} {ρ : Nat ↪ Nat}, SplitAlign.Scrambled raw ((complete f).relabel ρ) →
      DenseRecovery.attemptSplitParity raw = some false) ∧
    (∀ k, 2160000*(3+k) < n →
      Probe.scan k ((complete f).restrict 0 true) = false ∧ Probe.scan k (complete f) = false) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let g := RotationMap.expander (Fin n)
  let m := Fintype.card g.edges
  let reindex : Fin m ≃ g.edges := (Fintype.equivFin g.edges).symm
  let ends := g.edgeEnds ∘ reindex
  let src := (CNF.tseitinFormula ends charge).to3CNF
  let f := src.relabel (finSplitLabel m)
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph ends).Connected := by
    change (Multigraph.toSimpleGraph (g.edgeEnds ∘ reindex)).Connected
    rw [Multigraph.toSimpleGraph_comp,g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  have adequate : ScaledExpansion (Multigraph.edgeCut ends) 6000 := by
    intro s
    change min s.card (Fintype.card (Fin n)-s.card) ≤ 6000*(Multigraph.edgeCut (g.edgeEnds ∘ reindex) s).card
    rw [Multigraph.card_edgeCut_comp]
    exact scaled_expander g lower s
  have deg (v : Fin n) : (Multigraph.incidence ends v).card ≤ 120 := by
    change (Multigraph.incidence (g.edgeEnds ∘ reindex) v).card ≤ 120
    rw [Multigraph.card_incidence_comp]
    simpa using g.card_incidence_edgeEnds_le v
  have width : RowBound f 3 := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    simpa only [Clause.length_relabel] using CNF.length_le_three_of_mem_to3CNF hq
  have no : ¬ f.Satisfiable := fun model => CNF.not_satisfiable_tseitinFormula (ends := ends) odd
    ((CNF.satisfiable_to3CNF _).mp ((CNF.satisfiable_relabel (finSplitLabel m).injective src).mp model))
  have bound (w : Nat) (three : 3 ≤ w) (proof : Derivation (ClauseInputs f) 2 w (clauseFact [])) :
      n ≤ 2160000*w := by
    let back := Function.invFun (finSplitLabel m)
    have inverse : Function.LeftInverse back (finSplitLabel m) := Function.leftInverse_invFun (finSplitLabel m).injective
    have moved := labels_pull_derivation (finSplitLabel m) back inverse
      (fun _ hr => (CNF.length_le_three_of_mem_to3CNF hr).trans three) proof
    have cost := split_budget connected adequate (by decide) deg moved (fun a => by simp [pullLabels,clauseFact])
    have rate : 6000*(w*120) = 720000*w := by ring
    have positive : 1 ≤ 720000*w := by omega
    simpa only [Fintype.card_fin,rate,max_eq_right positive,Nat.reduceAdd,← Nat.mul_assoc,Nat.reduceMul] using cost
  have varsLower := bound (3+f.numVars) (Nat.le_add_right 3 _) (trace_width (Probe.trace_of_unsat f no) width)
  have roots := roots_of_many (f := f) (by omega)
  have recognizes {raw : CNF Nat} {ρ : Nat ↪ Nat} (shape : SplitAlign.Scrambled raw ((complete f).relabel ρ)) :
      DenseRecovery.attemptSplitParity raw = some false := by
    let edgeName : Fin m ↪ Nat := ⟨Fin.val,Fin.val_injective⟩
    let name : SplitRetag.SplitName ↪ Nat := ⟨splitVarToNat,splitVarToNat_injective⟩
    have changed : f = ((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name :=
      named_split_formula _
    change SplitAlign.Scrambled raw ((complete f).relabel ρ) at shape
    rw [changed] at roots shape
    have many : 3 ≤ Fintype.card (Fin n) := by simp; omega
    simpa only [odd,Bool.not_true] using DenseRecovery.attemptSplitParity_tseitin ends charge edgeName name
      connected many roots shape
  refine ⟨complete_width width,complete_primal roots,one_port_boundary roots,Probe.trace_scan 2 _ (hub_trace roots),
    prepare_complete roots,recognizes (scramble_self _),fun h => recognizes h,?_⟩
  intro k short
  have missed : Probe.scan k f = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact (not_le_of_gt short) (bound (3+k) (Nat.le_add_right 3 _)
      (trace_width (Probe.scan_trace k _ yes) width))
  exact ⟨(positive_scan_eq roots k).trans missed,(raw_scan_eq f k).trans missed⟩

end CanonicalResidual.DenseHub
