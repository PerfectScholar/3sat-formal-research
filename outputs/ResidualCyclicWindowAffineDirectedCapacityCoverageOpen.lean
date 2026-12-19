import ResidualCyclicWindowAffineDirectedCapacityCoverageControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility

set_option maxRecDepth 18000
set_option maxHeartbeats 3900000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev F := encCNF

def pathState : State := ObservedColour.state WidePairSupport.Capacity.ColourImages.Replay.path

def pathModel (v : Nat) : Bool := [0,4,6].contains v

theorem path_sat : Satisfiable pathState :=
  ⟨pathModel,(AffineRows.test_exact ..).mp (by decide +kernel),by decide +kernel⟩

set_option maxHeartbeats 15500000 in
theorem path_open : Signed.decideOn pathState = none := by decide +kernel

def OpenLanguage : Set State := {s | Admitted s ∧ Signed.decideOn s = none ∧ Satisfiable s}

theorem path_in_open : pathState ∈ OpenLanguage :=
  ⟨graph_admitted _,path_open,path_sat⟩

private theorem reject_unsat : ¬ Satisfiable reject := by
  simp [reject,Satisfiable,CNF.eval_cons,Clause.eval_nil]

def openAt (s : State) : State :=
  (Signed.decideOn s).elim s fun b => if b then pathState else reject

def openImage (f : CNF Nat) : State := openAt (image f)

theorem open_image_exact (f : CNF Nat) : openImage f ∈ OpenLanguage ↔ f ∈ ThreeSAT := by
  let s := image f
  have allowed := image_admitted f
  have result := image_exact f
  change openAt s ∈ OpenLanguage ↔ _
  cases h : Signed.decideOn s with
  | none =>
    have keep : openAt s = s := by simp [openAt,h]
    rw [keep]
    exact ⟨fun yes => result.mp yes.2.2,fun sat => ⟨allowed,h,result.mpr sat⟩⟩
  | some b =>
    have answer := (Signed.decide_on_exact ((binary_exact s).mp allowed.1) h).trans result
    cases b
    · have no : openAt s = reject := by simp [openAt,h]
      rw [no]
      exact ⟨fun yes => (reject_unsat yes.2.2).elim,fun sat => (Bool.false_ne_true (answer.mpr sat)).elim⟩
    · have yes : openAt s = pathState := by simp [openAt,h]
      rw [yes]
      exact iff_of_true path_in_open (answer.mp rfl)

attribute [local irreducible] Signed.decideOn in
theorem open_image_poly : ComputableInPolyTime openImage F Code := by
  let replace := (snd Code B).ite (const (encOut := Code) pathState) (const (encOut := Code) reject)
  exact (optionElimWithInput (body := fun (_ : State) b => if b then pathState else reject)
    Signed.decide_on_poly id' replace).comp image_poly

def openMaterialize (s : State) : CNF Nat :=
  if (Signed.decideOn s).isSome then [[]] else materialize s

attribute [local irreducible] materialize Signed.decideOn in
theorem open_materialize_poly : ComputableInPolyTime openMaterialize Code F :=
  (optionIsSome Signed.decide_on_poly).ite (const [[]]) materialize_poly

theorem open_materialize_exact (s : State) :
    openMaterialize s ∈ ThreeSAT ↔ s ∈ OpenLanguage := by
  cases h : Signed.decideOn s with
  | none =>
    have keep : openMaterialize s = materialize s := by simp [openMaterialize,h]
    rw [keep,materialize_exact]
    exact ⟨fun yes => ⟨yes.1,h,yes.2⟩,fun yes => ⟨yes.1,yes.2.2⟩⟩
  | some b =>
    have no : openMaterialize s = [[]] := by simp [openMaterialize,h]
    rw [no]
    have rejectCNF : ¬ (([[]] : CNF Nat) ∈ ThreeSAT) := by
      simp [ThreeSAT,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]
    exact ⟨fun yes => (rejectCNF yes).elim,fun yes => ((by simpa [h] using yes.2.1) : False).elim⟩

theorem open_language_complete : NPComplete Code OpenLanguage := by
  have forward : PolyTimeReducible F Code ThreeSAT OpenLanguage :=
    ⟨openImage,open_image_poly,fun f => (open_image_exact f).symm⟩
  have back : PolyTimeReducible Code F OpenLanguage ThreeSAT :=
    ⟨openMaterialize,open_materialize_poly,fun s => (open_materialize_exact s).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans forward⟩

def DisjointTriples (s : State) : Prop :=
  (∀ e ∈ s.1,e.vars.length = 3) ∧
    ∀ e ∈ s.1, ∀ d ∈ s.1,e ≠ d → ∀ x ∈ e.vars,x ∉ d.vars

theorem open_image_disjoint (f : CNF Nat) : DisjointTriples (openImage f) := by
  unfold openImage openAt
  cases h : Signed.decideOn (image f) with
  | none => exact image_disjoint_triples f
  | some b =>
    cases b
    · simp [DisjointTriples,reject]
    · exact graph_disjoint_triples _

theorem exact_three_residual_equivalence :
    (∃ next : State → Bool,ComputableInPolyTime next Code B ∧
      ∀ s,Admitted s → DisjointTriples s → Signed.decideOn s = none →
        (next s = true ↔ Satisfiable s)) ↔
    ∃ solve : CNF Nat → Bool,ComputableInPolyTime solve F B ∧
      ∀ f,solve f = true ↔ f ∈ ThreeSAT := by
  constructor
  · rintro ⟨next,time,exact⟩
    refine ⟨completeWith next,complete_with_poly time,fun f => ?_⟩
    let s := image f
    change (Signed.decideOn s).getD (next s) = true ↔ f ∈ ThreeSAT
    cases h : Signed.decideOn s with
    | none => exact (exact s (image_admitted f) (image_disjoint_triples f) h).trans (image_exact f)
    | some b =>
      exact (Signed.decide_on_exact ((binary_exact s).mp (image_admitted f).1) h).trans (image_exact f)
  · intro h
    obtain ⟨next,time,exact⟩ := residual_equivalence.mpr h
    exact ⟨next,time,fun s good _ openCase => exact s good openCase⟩

theorem P_eq_NP_of_disjoint_residual_solver {next : State → Bool}
    (time : ComputableInPolyTime next Code B)
    (exactOnOpen : ∀ s,Admitted s → DisjointTriples s → Signed.decideOn s = none →
      (next s = true ↔ Satisfiable s)) {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨solve,native,correct⟩ := exact_three_residual_equivalence.mp ⟨next,time,exactOnOpen⟩
  exact PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve native correct enc

#print axioms path_open
#print axioms path_in_open
#print axioms open_image_exact
#print axioms open_image_poly
#print axioms open_language_complete
#print axioms open_image_disjoint
#print axioms exact_three_residual_equivalence
#print axioms P_eq_NP_of_disjoint_residual_solver

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Coverage
