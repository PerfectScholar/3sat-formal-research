import ResidualComponentCutSignedQuotientSchedule
import ResidualSemanticSupportBinaryQuotientNative

/-! Bit bounds and the expander obstruction for the signed fixed residuals. -/
namespace CanonicalResidual.ComponentCutSignedQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport
open ComponentCutLocalClosure (Stage StateBound)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

private abbrev C := encCNF
private abbrev B := encBool
private abbrev E := ParityReach.encEdges
private abbrev Q := encPair C E
private abbrev S := encPair B C

theorem afterLocal_poly : ComputableInPolyTime afterLocal Q S := by
  let empty := (listIsEmpty' ParityReach.encEdge).comp (snd C E)
  exact empty.ite ((const true).prod (fst C E)) ((const false).prod BinaryQuotient.contract_poly)

set_option maxHeartbeats 800000 in
theorem step_poly : ComputableInPolyTime step S S := by
  have package : ComputableInPolyTime (fun g : CNF Nat => (g,BinaryQuotient.edges g)) C Q :=
    id'.prod BinaryQuotient.edges_poly
  have close := ComponentCutLocalClosure.prepare_poly.comp (snd B C)
  have active := (afterLocal_poly.comp package).comp close
  exact ((fst B C).ite id' active).of_enc_eq (fun _ => rfl)

theorem prepareState_poly : ComputableInPolyTime prepareState C S := by
  have count := (length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have rounds := unary_add' count (const 1)
  exact (iterate_spec rounds ComponentCutLocalClosure.start_poly step_poly
    (fun f (_ : Nat) s => StateBound f s)
    ComponentCutLocalClosure.start_bound (fun _ _ _ _ good => step_bound good)
    ComponentCutLocalClosure.stageSize_poly
    (fun f _ _ _ good => ComponentCutLocalClosure.stageSize_bound f good)).1

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  (snd B C).comp prepareState_poly

def run (k : Nat) (f : CNF Nat) : Option Bool := ComponentCuts.solve k (prepare f)

theorem run_exact (k : Nat) : ComponentCuts.Sound (run k) := by
  intro f b got
  exact (ComponentCuts.solve_exact k got).trans (prepare_sat f)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) C (encOption B) :=
  (ComponentCuts.solve_poly k).comp prepare_poly

theorem run_refutation (k : Nat) : RefutesAt (run k) (3+k) := by
  intro f width got
  exact transfer_rows le_rfl (solve_refutation k (prepare_width width) got)
    (prepare_rows (Nat.le_add_right 3 k) width)

theorem pipeline_expander_undecided (n : Nat) (large : 2 ≤ n) :
    ∃ bad : CNF Nat, ¬ bad.Satisfiable ∧ RowBound bad 3 ∧ bad.length ≤ n*2^120*120 ∧
      ∀ k, 2160000 * (3+k) < n → run k bad = none := by
  obtain ⟨bad,unsat,width,size,barrier⟩ := ComponentCutLocalClosure.covered_expander_undecided n large
  refine ⟨bad,unsat,width,size,fun k enough => ?_⟩
  exact barrier (prepare bad) 3 k (prepare_width width) (prepare_sat bad).mp
    (prepare_rows le_rfl width) (by simpa only [max_eq_right (Nat.le_add_right 3 k)] using enough)

theorem every_fixed_depth_misses_signed_residual (k : Nat) :
    ∃ g : CNF Nat, Fixed g ∧ ¬ g.Satisfiable ∧ ComponentCuts.solve k g = none := by
  let n := 2160000 * (3+k)+1
  obtain ⟨f,unsat,width,_,miss⟩ := pipeline_expander_undecided n (by dsimp [n]; omega)
  exact ⟨prepare f,prepare_fixed width,fun model => unsat ((prepare_sat f).mp model),
    miss k (Nat.lt_succ_self _)⟩

theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, Fixed f → (ask f = true ↔ f.Satisfiable))
    {InputType : Type} (enc : InputType ↪ List Bool) : P enc = NP enc := by
  let decideThree (f : CNF Nat) := if ComponentCutLocalClosure.widthCheck f then ask (prepare f) else false
  have code : ComputableInPolyTime decideThree C B :=
    ComponentCutLocalClosure.widthCheck_poly.ite (native.comp prepare_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideThree code _ enc
  intro f
  change decideThree f = true ↔ RowBound f 3 ∧ f.Satisfiable
  rw [← ComponentCutLocalClosure.widthCheck_iff]
  by_cases width : ComponentCutLocalClosure.widthCheck f = true
  · simpa [decideThree,width] using
      (correct (prepare f) (prepare_fixed ((ComponentCutLocalClosure.widthCheck_iff f).mp width))).trans
        (prepare_sat f)
  · simp [decideThree,width]

end CanonicalResidual.ComponentCutSignedQuotient
