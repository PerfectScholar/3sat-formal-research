import ResidualCyclicWindowAffineDirectedCapacityCoverage

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev G := XORSAT.encoding
abbrev Code := encPair G F
private abbrev T := encPair Code F

private theorem binary_poly : ComputableInPolyTime binary Code B :=
  (computableInPolyTime_all_length_le 2).comp (snd G F)

private theorem trial_poly : ComputableInPolyTime Signed.trial Code T :=
  id'.prod Signed.recover_poly

private theorem trial_covers_poly : ComputableInPolyTime Signed.trialCovers T B :=
  SignedCoverStream.implies_poly.comp (((map Signed.equation_poly).comp (snd Code F)).prod (fst Code F).fst')

private theorem trial_formula_poly : ComputableInPolyTime Signed.trialFormula T F :=
  listAppend' (fst Code F).snd' (snd Code F)

attribute [local irreducible] Signed.trial Signed.trialCovers Signed.trialFormula binary in
theorem materialize_poly : ComputableInPolyTime materialize Code F :=
  ((bool_and' (binary_poly.comp (fst Code F)) trial_covers_poly).ite trial_formula_poly (const [[]])).comp trial_poly

def isThree (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

theorem is_three_exact (f : CNF Nat) : isThree f = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
  simp [isThree,List.all_eq_true]

def reject : State := ([],[[]])

def image (f : CNF Nat) : State := if isThree f then ObservedColour.source f else reject

theorem image_admitted (f : CNF Nat) : Admitted (image f) := by
  by_cases good : isThree f = true
  · simpa [image,good,ObservedColour.source] using graph_admitted (ObservedColour.attackGraph f)
  · have h : admits reject = true := by decide +kernel
    simpa [image,good] using (admits_exact reject).mp h

theorem image_disjoint_triples (f : CNF Nat) :
    (∀ e ∈ (image f).1,e.vars.length = 3) ∧
    ∀ e ∈ (image f).1, ∀ d ∈ (image f).1,e ≠ d → ∀ x ∈ e.vars,x ∉ d.vars := by
  by_cases good : isThree f = true
  · simpa [image,good,ObservedColour.source] using graph_disjoint_triples (ObservedColour.attackGraph f)
  · simp [image,good,reject]

theorem image_exact (f : CNF Nat) : Satisfiable (image f) ↔ f ∈ ThreeSAT := by
  change Satisfiable (image f) ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
  by_cases good : isThree f = true
  · rw [image,ite_eq_left good,ObservedColour.source]
    exact (ObservedColour.scoped_state_models (ObservedColour.attack_graph_frame f).edges_scoped).trans
      ((ObservedColour.attack_graph_exact f).trans (and_iff_right ((is_three_exact f).mp good)).symm)
  · have no : ¬ ∀ r ∈ f,r.length ≤ 3 := fun width => good ((is_three_exact f).mpr width)
    simp [image,good,no,reject,Satisfiable,CNF.eval_cons,Clause.eval_nil]

attribute [local irreducible] ObservedColour.source in
theorem image_poly : ComputableInPolyTime image F Code := by
  unfold image isThree
  exact (computableInPolyTime_all_length_le 3).ite ObservedColour.source_poly (const reject)

theorem language_complete : NPComplete Code Language := by
  have forward : PolyTimeReducible F Code ThreeSAT Language := ⟨image,image_poly,fun f =>
    ⟨fun sat => ⟨image_admitted f,(image_exact f).mpr sat⟩,fun hit => (image_exact f).mp hit.2⟩⟩
  have back : PolyTimeReducible Code F Language ThreeSAT := ⟨materialize,materialize_poly,fun s =>
    (materialize_exact s).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans forward⟩

def completeWith (next : State → Bool) (f : CNF Nat) : Bool :=
  let s := image f
  (Signed.decideOn s).getD (next s)

theorem complete_with_exact (next : State → Bool)
    (exactOnOpen : ∀ s,Admitted s → Signed.decideOn s = none → (next s = true ↔ Satisfiable s))
    (f : CNF Nat) : completeWith next f = true ↔ f ∈ ThreeSAT := by
  let s := image f
  change (Signed.decideOn s).getD (next s) = true ↔ f ∈ ThreeSAT
  cases h : Signed.decideOn s with
  | none => exact (exactOnOpen s (image_admitted f) h).trans (image_exact f)
  | some b =>
    exact (Signed.decide_on_exact ((binary_exact s).mp (image_admitted f).1) h).trans (image_exact f)

attribute [local irreducible] image Signed.decideOn in
theorem complete_with_poly {next : State → Bool} (time : ComputableInPolyTime next Code B) :
    ComputableInPolyTime (completeWith next) F B :=
  (optionGetDWithInput Signed.decide_on_poly time).comp image_poly

theorem residual_equivalence :
    (∃ next : State → Bool,ComputableInPolyTime next Code B ∧
      ∀ s,Admitted s → Signed.decideOn s = none → (next s = true ↔ Satisfiable s)) ↔
    ∃ solve : CNF Nat → Bool,ComputableInPolyTime solve F B ∧
      ∀ f,solve f = true ↔ f ∈ ThreeSAT := by
  constructor
  · rintro ⟨next,time,exact⟩
    exact ⟨completeWith next,complete_with_poly time,complete_with_exact next exact⟩
  · rintro ⟨solve,time,exact⟩
    refine ⟨solve ∘ materialize,time.comp materialize_poly,fun s good _ => ?_⟩
    exact (exact (materialize s)).trans ((materialize_exact s).trans
      ⟨fun h => h.2,fun sat => ⟨good,sat⟩⟩)

theorem P_eq_NP_of_residual_solver {next : State → Bool} (time : ComputableInPolyTime next Code B)
    (exactOnOpen : ∀ s,Admitted s → Signed.decideOn s = none → (next s = true ↔ Satisfiable s))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (completeWith next) (complete_with_poly time)
    (complete_with_exact next exactOnOpen) enc

#print axioms materialize_poly
#print axioms image_disjoint_triples
#print axioms image_exact
#print axioms image_poly
#print axioms language_complete
#print axioms complete_with_poly
#print axioms residual_equivalence
#print axioms P_eq_NP_of_residual_solver

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage
