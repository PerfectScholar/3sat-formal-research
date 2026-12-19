import ResidualAffineExpanderChain
import ResidualAffineNormalized
import ResidualDenseHubTraceLower

/-! On the same dense images, the split-depth lower bound coexists with a polynomial affine check. -/
namespace CanonicalResidual.DenseHub

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM BitString Finset DistinctSupports
open DenseCore (complete HasTwoRoots originalName)
open SemanticSupport (Derivation ClauseInputs clauseFact ScaledExpansion)
open AffineCertificate (Gate rows equation mapGate)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

private theorem roots_of_many {f : CNF Nat} (many : 1 < f.numVars) : HasTwoRoots f := by
  have count : 1 < f.distinctVars.toFinset.card := by
    rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars f),CNF.length_distinctVars]
    exact many
  obtain ⟨u,hu,v,hv,apart⟩ := Finset.one_lt_card.mp count
  exact ⟨u,List.mem_toFinset.mp hu,v,List.mem_toFinset.mp hv,apart⟩

private theorem source_in_true_phase (f : CNF Nat) : f.relabel originalName ⊆ (complete f).restrict 0 true := by
  intro r hr
  have away : ∀ b : Bool, (0,b) ∉ r := by
    intro b live
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,_,same⟩ := List.mem_map.mp live
    exact DenseCore.shift_ne_zero _ (congrArg Prod.fst same)
  refine CNF.mem_restrict.mpr ⟨r,source_sub hr,away true,?_⟩
  exact List.filter_eq_self.mpr fun l hl => by
    simp only [decide_eq_true_iff,ne_eq]
    rintro rfl
    exact away false hl

private theorem blocks_refute {gs : List Gate} {g : CNF Nat} {name : Nat → Nat}
    (original : ¬ CNF.Satisfiable (gs.flatMap rows)) (present : CNF.relabel name (gs.flatMap rows) ⊆ g) :
    AffineCertificate.reject g = true := by
  apply AffineCertificate.reject_of_rows (gs := gs.map (mapGate name))
  · intro k hk
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hk
    rw [AffineCertificate.rows_mapGate]
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact present (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨l,hl,hq⟩))
  · rintro ⟨a,model⟩
    apply original
    refine ⟨a ∘ name,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    obtain ⟨l,hl,used⟩ := List.mem_flatMap.mp hr
    have eqn := model (equation (mapGate name l)) (List.mem_map_of_mem (List.mem_map_of_mem hl))
    have shown := (AffineCertificate.rows_equation (a ∘ name) l).mpr ((AffineCertificate.holds_mapGate ..).mp eqn)
    exact (CNF.eval_eq_true_iff ..).mp shown r used

def rejectPrepared (input : CNF Nat) : Bool := AffineCertificate.reject (prepare input)

theorem rejectPrepared_poly : ComputableInPolyTime rejectPrepared encCNF encBool :=
  AffineCertificate.reject_poly.comp prepare_poly

theorem rejectPrepared_sound {f : CNF Nat} (answer : rejectPrepared f = true) : ¬ f.Satisfiable :=
  fun yes => AffineCertificate.reject_sound answer ((prepare_sat f).mpr yes)

theorem rejectPrepared_gate_exact {gs : List Gate} (roots : HasTwoRoots (gs.flatMap rows)) :
    rejectPrepared (complete (gs.flatMap rows)) = true ↔ ¬ CNF.Satisfiable (gs.flatMap rows) := by
  constructor
  · intro rejected yes
    exact rejectPrepared_sound rejected ((DenseCore.complete_sat _).mpr yes)
  · intro unsat
    unfold rejectPrepared
    rw [prepare_complete roots]
    exact blocks_refute unsat (source_in_true_phase _)

private def oneCharge {n : Nat} (root : Fin n) (v : Fin n) : Bool := decide (v = root)

theorem affine_expander_positive (n : Nat) (large : 8640000 < n) :
    ∃ f : CNF Nat,
      f.length ≤ 488*n ∧
      CompletePrimal (complete f) ∧
      RowBound (complete f) 3 ∧
      TwoTerminal.localRows (complete f) (interior f) = complete f ∧
      (ThreePortEdges.boundary (TwoTerminal.localRows (complete f) (interior f)) (interior f)).toFinset = {0} ∧
      Probe.scan 2 ((complete f).restrict 0 false) = true ∧
      prepare (complete f) = (complete f).restrict 0 true ∧
      ((complete f).restrict 0 true).length ≤ 22448*n ∧
      rejectPrepared (complete f) = true ∧
      ¬ ((complete f).restrict 0 true).Satisfiable ∧
      ∀ k, 2160000*(3+k) < n → Probe.scan k ((complete f).restrict 0 true) = false := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let g := RotationMap.expander (Fin n)
  let m := Fintype.card g.edges
  let reindex : Fin m ≃ g.edges := (Fintype.equivFin g.edges).symm
  let ends := g.edgeEnds ∘ reindex
  let enc : AffineExpanderChain.Name (Fin n) (Fin m) ↪ Nat := ⟨Encodable.encode,Encodable.encode_injective⟩
  let charge : Fin n → Bool := oneCharge 0
  let f := AffineExpanderChain.formula enc ends charge
  have deg (v : Fin n) : (Multigraph.incidence ends v).card ≤ 120 := by
    change (Multigraph.incidence (g.edgeEnds ∘ reindex) v).card ≤ 120
    rw [Multigraph.card_incidence_comp]
    simpa using g.card_incidence_edgeEnds_le v
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph ends).Connected := by
    change (Multigraph.toSimpleGraph (g.edgeEnds ∘ reindex)).Connected
    rw [Multigraph.toSimpleGraph_comp,g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  have adequate : ScaledExpansion (Multigraph.edgeCut ends) 6000 := by
    intro s
    change min s.card (Fintype.card (Fin n)-s.card) ≤ 6000*(Multigraph.edgeCut (g.edgeEnds ∘ reindex) s).card
    rw [Multigraph.card_edgeCut_comp]
    exact SemanticSupport.scaled_expander g lower s
  have odd : parityOn univ charge = true := by simp [charge,oneCharge,parityOn,filter_eq']
  have no : ¬ f.Satisfiable := fun model => CNF.not_satisfiable_tseitinFormula (ends := ends) odd
    ((AffineExpanderChain.formula_satisfiable enc ends charge).mp model)
  have width : RowBound f 3 := fun r hr => (AffineExpanderChain.formula_width enc ends charge r hr).le
  have small : f.length ≤ 488*n := by
    simpa only [Fintype.card_fin,Nat.reduceAdd,Nat.reduceMul] using
      AffineExpanderChain.formula_length enc ends charge deg
  have bound (w : Nat) (three : 3 ≤ w) (proof : Derivation (ClauseInputs f) 2 w (clauseFact [])) :
      n ≤ 2160000*w := by
    have cost := AffineExpanderChain.refutation_lower connected adequate (by decide) deg proof
      (fun a => by simp [clauseFact])
    have rate : 6000*(w*120) = 720000*w := by ring
    have positive : 1 ≤ 720000*w := by omega
    simpa only [Fintype.card_fin,rate,max_eq_right positive,Nat.reduceAdd,← Nat.mul_assoc,Nat.reduceMul] using cost
  have varsLower := bound (3+f.numVars) (Nat.le_add_right 3 _) (trace_width (Probe.trace_of_unsat f no) width)
  have roots := roots_of_many (f := f) (by omega)
  have noEmpty : [] ∉ f := by
    intro present
    have := AffineExpanderChain.formula_width enc ends charge [] present
    contradiction
  have absent := Probe.trace_scan 2 _ (hub_trace roots)
  have pinSize : ((complete f).restrict 0 true).length ≤ 22448*n := by
    have vars : f.numVars ≤ 3*f.length :=
      (List.toFinset_card_le f.vars).trans (CNF.length_vars_le_mul_length width)
    have rows := pinned_linear_bound f
    omega
  refine ⟨f,small,complete_primal roots,complete_width width,one_port_local_of_no_empty noEmpty,
    one_port_boundary roots,absent,prepare_complete roots,pinSize,(rejectPrepared_gate_exact roots).mpr no,
    fun yes => no ((DenseCore.complete_sat f).mp ((true_phase_sat absent).mp yes)),?_⟩
  intro k fallsShort
  apply Bool.eq_false_iff.mpr
  intro answer
  have base := (positive_trace_iff roots k).mp (Probe.scan_trace k _ answer)
  exact (not_le_of_gt fallsShort) (bound (3+k) (Nat.le_add_right 3 k) (trace_width base width))

end CanonicalResidual.DenseHub
