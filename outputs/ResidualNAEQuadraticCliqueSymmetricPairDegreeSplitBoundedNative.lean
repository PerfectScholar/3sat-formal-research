import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitBoundedMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ClassCounts
open Iteration (Feasible evalInteger evalInteger_exact)

set_option maxHeartbeats 1950000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Ns := encList N
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev E := encEnergy
private abbrev F := Activation.encFrame
private abbrev ScaleNames := encPair I Ns
private abbrev ScaleName := encPair I N

private theorem energy_mass_poly : ComputableInPolyTime Budget.mass E N := by
  let target := intBin_natAbs.comp (fst I Ws)
  let rows := binary_sum.comp ((map (intBin_natAbs.comp (snd K I))).comp (snd I Ws))
  exact binary_add' target rows

private theorem gate_names_poly : ComputableInPolyTime gateNames Ws Ns := cons' (const 0) live_poly

private theorem gate_scale_poly : ComputableInPolyTime gateScale E I :=
  intBin_add' (intBin_natCast.comp energy_mass_poly) (const 2)

private theorem gate_anchor_poly : ComputableInPolyTime gateAnchor E I := by
  let count := intBin_natCast.comp ((length_list_binary N).comp (gate_names_poly.comp (snd I Ws)))
  exact intBin_sub' (intBin_mul' gate_scale_poly count) (intBin_add' (fst I Ws) (const 1))

private theorem gate_charges_poly : ComputableInPolyTime (fun p : Int × List Nat => gateCharges p.1 p.2) ScaleNames Ds := by
  let base := unary_items_poly.comp ((snd I N).prod (const 0))
  let d := snd ScaleName D
  let k := (fst ScaleName D).fst'
  let scale := d.fst'.prod (intBin_mul' k d.snd')
  let localUnits := mapWithInput (f := fun (p : Int × Nat) d => scaleCharge p.1 d) base scale
  exact flatMapWithInput (f := fun (p : Int × List Nat) v => (unaryItems (v,0)).map (scaleCharge p.1))
    (snd I Ns) (localUnits.comp ((fst ScaleNames N).fst'.prod (snd ScaleNames N)))

private theorem gate_interactions_poly : ComputableInPolyTime (fun p : Int × List Nat => gateInteractions p.1 p.2) ScaleNames Ws := by
  let base := local_bonds_poly.comp ((snd I N).prod (const 0))
  let r := snd ScaleName W
  let k := (fst ScaleName W).fst'
  let scale := r.fst'.prod (intBin_mul' k r.snd')
  let localLinks := mapWithInput (f := fun (p : Int × Nat) r => scaleInteraction p.1 r) base scale
  exact flatMapWithInput (f := fun (p : Int × List Nat) v => (localBonds (v,0)).map (scaleInteraction p.1))
    (snd I Ns) (localLinks.comp ((fst ScaleNames N).fst'.prod (snd ScaleNames N)))

theorem activate_energy_poly : ComputableInPolyTime activateEnergy E (encPair Ds Ws) := by
  let key := fst K I
  let relabel := ((value_vertex_poly.comp key.fst').prod (value_vertex_poly.comp key.snd')).prod (snd K I)
  let addGates := gate_scale_poly.prod (gate_names_poly.comp (snd I Ws))
  let unary := cons' ((const (encOut := N) 0).prod gate_anchor_poly) (gate_charges_poly.comp addGates)
  let bonds := listAppend' ((map relabel).comp (snd I Ws)) (gate_interactions_poly.comp addGates)
  exact unary.prod bonds

def boundedCore (e : Energy) : Model := activateEnergy (Budget.normalize e)

def boundedFrame (e : Energy) : Energy × List Key := output (boundedCore e)

theorem bounded_frame_poly : ComputableInPolyTime boundedFrame E F :=
  output_poly.comp (activate_energy_poly.comp Recover.normalize_poly)

theorem bounded_frame_exact (e : Energy) : Feasible (boundedFrame e).1 ↔ Feasible e :=
  (activated_output_exact (Budget.normalize e)).trans (Budget.normalize_feasible e)

private theorem bounded_core_proper (e : Energy) : ∀ b ∈ (boundedCore e).2, b.1.1 ≠ b.1.2 :=
  activated_proper (fun r hr => ((Fixed.normalize_canonical e).2 r hr).1.ne)

theorem bounded_frame_sparse (e : Energy) : SparseFrame (boundedFrame e) :=
  ⟨output_pure (activated_positive (Budget.normalize e)),output_subcubic _,output_bipartite _⟩

theorem bounded_frame_cascade_declines (e : Energy) : TwoSum.Forest.recognizeWithForest (boundedFrame e).1 = none :=
  model_forest_cascade_declines (bounded_core_proper e) (fun d hd => (activated_positive _ d hd).le)
    (activated_anchor_live (Budget.normalize e)) (activated_span (Budget.normalize e))

theorem bounded_formula_mass (f : CNF Nat) : Budget.mass (boundedFrame (Residual.source f).2).1 ≤
    activatedMassCap (4*(Residual.source f).1) :=
  activated_mass_cap (Fixed.normalize_canonical _) ((Budget.transport_mass [] (Residual.source f).2).trans (Residual.source_budget f))

abbrev encUnaryEnergy := encPair encIntUnary (encList (encPair encKey encIntUnary))
abbrev encUnaryFrame := encPair encUnaryEnergy (encList encKey)

private def boundInt (cap : Nat) (z : Int) : Int :=
  if z < 0 then Int.negSucc (min cap (z.natAbs-1)) else ((min cap z.natAbs : Nat) : Int)

private theorem bound_int_eq {cap : Nat} {z : Int} (h : z.natAbs ≤ cap) : boundInt cap z = z := by
  cases z with
  | ofNat n =>
    change n ≤ cap at h
    change (if (n : Int) < 0 then Int.negSucc (min cap (n-1)) else ((min cap n : Nat) : Int)) = (n : Int)
    rw [ite_eq_right (not_lt_of_ge (Int.natCast_nonneg n)),Nat.min_eq_right h]
  | negSucc n =>
    have le : n ≤ cap := by change n+1 ≤ cap at h; omega
    simp [boundInt,Nat.min_eq_right le]

private theorem bound_int_poly : ComputableInPolyTime (fun p : Nat × Int => boundInt p.1 p.2)
    (encPair U I) encIntUnary := by
  let cap := fst U I
  let value := snd U I
  let abs := intBin_natAbs.comp value
  let negative := intBin_lt' value (const 0)
  let minusOne := binary_sub' abs (const 1)
  exact (negative.ite (int_negSucc.comp (binary_min_unary' cap minusOne))
    (int_natCast.comp (binary_min_unary' cap abs))).of_enc_eq (fun p => by simp [boundInt,Function.comp_apply])

private def boundEnergy (cap : Nat) (e : Energy) : Energy :=
  (boundInt cap e.1,e.2.map fun r => (r.1,boundInt cap r.2))

private theorem bound_energy_eq {cap : Nat} {e : Energy} (fits : Budget.mass e ≤ cap) : boundEnergy cap e = e := by
  apply Prod.ext
  · exact bound_int_eq (by unfold Budget.mass at fits; omega)
  · change e.2.map (fun r => (r.1,boundInt cap r.2)) = e.2
    calc
      _ = e.2.map id := by
        apply List.map_congr_left
        intro r hr
        have abs := List.single_le_sum (fun n _ => Nat.zero_le n) r.2.natAbs
          (List.mem_map_of_mem (f := fun t : Coupling => t.2.natAbs) hr)
        have edge : Budget.edgeMass e.2 ≤ cap := by unfold Budget.mass at fits; omega
        exact Prod.ext rfl (bound_int_eq (abs.trans edge))
      _ = e.2 := List.map_id _

private theorem bound_energy_poly : ComputableInPolyTime (fun p : Nat × Energy => boundEnergy p.1 p.2)
    (encPair U E) encUnaryEnergy := by
  let ctx := fst (encPair U E) W
  let row := snd (encPair U E) W
  let recode := row.fst'.prod (bound_int_poly.comp (ctx.fst'.prod row.snd'))
  let rows := mapWithInput (f := fun (p : Nat × Energy) r => (r.1,boundInt p.1 r.2)) (snd U E).snd' recode
  exact (bound_int_poly.comp ((fst U E).prod (snd U E).fst')).prod rows

private theorem activated_mass_cap_poly : ComputableInPolyTime activatedMassCap U U := by
  let b := id' (encIn := U)
  let n := unary_add' (const 1) (unary_mul' (const 2) b)
  let r := unary_add' b (unary_mul' (const 4) n)
  let mass := unary_add' (unary_add' (unary_mul' (unary_mul' (const 14) (unary_add' b (const 2))) n)
    (unary_mul' (const 2) b)) (const 1)
  let wires := unary_mul' (unary_add' (unary_add' (const 1) (unary_mul' (const 3) n))
    (unary_mul' (const 2) r)) (unary_add' (unary_mul' (const 2) r) (const 1))
  exact unary_add' (unary_mul' (const 4) (unary_add' mass
    (unary_mul' (unary_mul' (const 4) (unary_add' mass (const 1))) wires))) (const 1)

theorem activated_mass_budget_poly : ComputableInPolyTime activatedMassCap U U :=
  activated_mass_cap_poly

def boundedFormula (f : CNF Nat) : Energy × List Key := boundedFrame (Residual.source f).2

theorem bounded_formula_unary_poly : ComputableInPolyTime boundedFormula encCNF encUnaryFrame := by
  let binary := bounded_frame_poly.comp ((snd U E).comp Residual.source_poly)
  let cap := activated_mass_cap_poly.comp (unary_mul' (const 4) ((fst U E).comp Residual.source_poly))
  have result := (bound_energy_poly.comp (cap.prod binary.fst')).prod binary.snd'
  exact result.of_enc_eq (fun f => by
    change encUnaryFrame (boundedFormula f) =
      encUnaryFrame (boundEnergy (activatedMassCap (4*(Residual.source f).1)) (boundedFormula f).1,(boundedFormula f).2)
    have equal : boundEnergy (activatedMassCap (4*(Residual.source f).1)) (boundedFormula f).1 = (boundedFormula f).1 :=
      bound_energy_eq (bounded_formula_mass f)
    exact congrArg (fun e => encUnaryFrame (e,(boundedFormula f).2)) equal.symm)

def UnaryResidualFeasible : Set (Energy × List Key) :=
  {q | SparseFrame q ∧ TwoSum.Forest.recognizeWithForest q.1 = none ∧ Feasible q.1}

theorem unary_residual_hard : NPHard encUnaryFrame UnaryResidualFeasible := by
  apply NAEEUThreeSAT_npHard.trans
  refine ⟨boundedFormula,bounded_formula_unary_poly,fun f => ?_⟩
  have semantic := (bounded_frame_exact (Residual.source f).2).trans (Residual.source_exact f)
  exact semantic.symm.trans ⟨fun h => ⟨bounded_frame_sparse _,bounded_frame_cascade_declines _,h⟩,fun h => h.2.2⟩

theorem unary_threshold_preservation_hard :
    coNPHard encUnaryFrame {q | SparseFrame q ∧ TwoSum.Forest.recognizeWithForest q.1 = none ∧ PreservesThreshold q} := by
  apply NAEEUThreeSAT_npHard.compl.trans
  refine ⟨boundedFormula,bounded_formula_unary_poly,fun f => ?_⟩
  have exact := (bounded_frame_exact (Residual.source f).2).trans (Residual.source_exact f)
  have preserve := (output_fixed_threshold_iff (activated_positive (Budget.normalize (Residual.source f).2))).trans
    (not_congr exact)
  exact preserve.symm.trans ⟨fun h => ⟨bounded_frame_sparse _,bounded_frame_cascade_declines _,h⟩,fun h => h.2.2⟩

theorem arbitrary_threeSAT_to_unary_residual : PolyTimeReducible encCNF encUnaryFrame ThreeSAT UnaryResidualFeasible :=
  unary_residual_hard encCNF ThreeSAT ThreeSAT_npComplete.1

theorem arbitrary_threeSAT_unary_residual_image : ∃ red : _ → Energy × List Key,
    ComputableInPolyTime red encCNF encUnaryFrame ∧
      ∀ f, SparseFrame (red f) ∧ TwoSum.Forest.recognizeWithForest (red f).1 = none ∧
        (f ∈ ThreeSAT ↔ Feasible (red f).1) := by
  obtain ⟨nae,cost,correct⟩ := NAEEUThreeSAT_npHard encCNF ThreeSAT ThreeSAT_npComplete.1
  refine ⟨boundedFormula ∘ nae,bounded_formula_unary_poly.comp cost,fun f => ?_⟩
  exact ⟨bounded_frame_sparse _,bounded_frame_cascade_declines _,
    (correct f).trans (((bounded_frame_exact _).trans (Residual.source_exact (nae f))).symm)⟩

theorem P_eq_NP_of_unary_residual_solver (solve : (Energy × List Key) → Bool)
    (cost : ComputableInPolyTime solve encUnaryFrame encBool)
    (correct : ∀ q, SparseFrame q → TwoSum.Forest.recognizeWithForest q.1 = none → (solve q = true ↔ Feasible q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ boundedFormula,cost.comp bounded_formula_unary_poly,fun f =>
    ((correct (boundedFormula f) (bounded_frame_sparse _) (bounded_frame_cascade_declines _)).trans
      ((bounded_frame_exact (Residual.source f).2).trans (Residual.source_exact f))).symm⟩

private def unitEdge : List Coupling := [((0,1),1)]

theorem bounded_weight_opposite_controls :
    Feasible (boundedFrame (-1,unitEdge)).1 ∧ ¬Feasible (boundedFrame (-2,unitEdge)).1 ∧
      TwoSum.Forest.recognizeWithForest (boundedFrame (-1,unitEdge)).1 = none ∧
      TwoSum.Forest.recognizeWithForest (boundedFrame (-2,unitEdge)).1 = none := by
  refine ⟨(bounded_frame_exact _).mpr ?_,fun h => ?_,bounded_frame_cascade_declines _,bounded_frame_cascade_declines _⟩
  · refine ⟨fun x => x == 1,?_⟩
    rw [← evalInteger_exact]
    have exact : evalInteger unitEdge (fun x => x == 1) = -1 := by decide
    rw [exact]
  · obtain ⟨a,ha⟩ := (bounded_frame_exact _).mp h
    have lo := Budget.floor_bound a unitEdge
    have upper : evalInteger unitEdge a ≤ -2 := by
      rw [← evalInteger_exact] at ha
      exact_mod_cast ha
    have floor : Budget.floor unitEdge = -1 := by decide
    omega

#eval (Budget.mass (boundedFrame (-1,unitEdge)).1,Budget.mass (boundedFrame (-2,unitEdge)).1)

#print axioms activate_energy_poly
#print axioms bounded_frame_exact
#print axioms bounded_frame_sparse
#print axioms bounded_frame_cascade_declines
#print axioms bounded_formula_mass
#print axioms bounded_formula_unary_poly
#print axioms unary_residual_hard
#print axioms unary_threshold_preservation_hard
#print axioms arbitrary_threeSAT_to_unary_residual
#print axioms arbitrary_threeSAT_unary_residual_image
#print axioms P_eq_NP_of_unary_residual_solver
#print axioms bounded_weight_opposite_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
