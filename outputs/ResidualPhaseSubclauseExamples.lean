import ResidualPhaseSubclauseNative
import ResidualPhaseSubclauseCriterion
import ResidualWidthThreeExamples

namespace CanonicalResidual.PhaseSubclause

open Cslib.Logic.PL

set_option maxRecDepth 32768
set_option maxHeartbeats 2600000

def frameExample : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)],
   [(0,false),(3,true),(5,true)],[(4,false),(5,false)]]

private def ternary : Clause Nat := [(1,true),(2,true),(3,true)]

theorem frameExample_strict : WidthThreeProjection.accepts (frameExample,0) = false ∧
    candidate (frameExample,0) = [[(4,false),(5,false)],ternary] := by
  decide +kernel

theorem frameExample_binary_rejects : ContextualBinaryPivot.summary (frameExample,0) = none := by
  let a (v : Nat) := v == 1
  let b (v : Nat) := v == 2
  let c (v : Nat) := v == 3
  have fails : TerminalCertificate.majorityCheck (ContextualBinaryPivot.phases (frameExample,0)) a b c = true :=
    by decide +kernel
  exact TerminalCertificate.checked_none fails

theorem frameExample_two_witnesses :
    let t := signatures ((frameExample,0),WidthThreeProjection.candidate (frameExample,0))
    [(1,true),(2,true)] ∈ t.1 ∧ [(3,true)] ∈ t.2 ∧
      [(1,true),(2,true)] ∉ t.2 ∧ [(3,true)] ∉ t.1 := by decide +kernel

def rescued : CNF Nat :=
  [[(1,false),(3,true),(5,true)],[(0,false),(1,true),(4,true)],[(1,true),(2,false),(5,true)],
   [(0,false),(2,true),(3,false)],[(0,true),(3,false),(5,true)],[(2,false),(4,false),(5,false)],
   [(0,true),(2,true),(3,true)]]

private def masks (v : Nat) : Nat × Nat × Nat :=
  ([(2,4,16),(0,9,17),(1,2,8),(1,4,32),(1,36,39),(4,16,31)] : List (Nat × Nat × Nat)).getD v (0,0,0)

private theorem rescued_contextual_stops : ContextualBinaryPivot.probeThree rescued = none := by
  have old : GuardSupport.SourceProjection.probeThree rescued = none := by decide +kernel
  have no : ContextualBinaryPivot.pick rescued = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    have small : v < 6 := of_decide_eq_true (List.all_eq_true.mp
      (show rescued.distinctVars.all (fun w => decide (w < 6)) = true by decide +kernel) v hv)
    have refuses : ContextualBinaryPivot.summary (rescued,v) = none := by
      apply TerminalCertificate.checked_none (a := (masks v).1.testBit)
        (b := (masks v).2.1.testBit) (c := (masks v).2.2.testBit)
      interval_cases v <;> decide +kernel
    simp [refuses]
  have one : ContextualBinaryPivot.step rescued = rescued := by simp [ContextualBinaryPivot.step,no]
  have stay : ContextualBinaryPivot.close rescued = rescued := by
    rw [ContextualBinaryPivot.close,Function.iterate_fixed one]
  simp only [ContextualBinaryPivot.probeThree,old,Option.elim_none,ContextualBinaryPivot.attempt,stay]
  decide +kernel

theorem rescued_old : WidthThreeProjection.probeThree rescued = none := by
  rw [WidthThreeProjection.probeThree,rescued_contextual_stops]
  decide +kernel

theorem rescued_new : close rescued = [] ∧ probeThree rescued = some true := by
  have allFalse : UniformAutarky.step rescued false = rescued := by decide +kernel
  have gone : close rescued = [] := by decide +kernel
  refine ⟨gone,?_⟩
  rw [probeThree,rescued_old]
  simp only [Option.elim_none,attempt,allFalse,gone]
  decide +kernel

private def refutesDeletions (p : BoundedPivot.Input) (r : Clause Nat) (masks : List Nat) : Bool :=
  r.all fun l => masks.any fun m =>
    ((ContextualBinaryPivot.withFrame p false).eval m.testBit ||
     (ContextualBinaryPivot.withFrame p true).eval m.testBit) && !(removeLiteral r l).eval m.testBit

private theorem rejects_of_deletions {p : BoundedPivot.Input} (wide : ∀ r ∈ p.1, r.length ≤ 3)
    {r : Clause Nat} (hr : r ∈ WidthThreeProjection.candidate p) (four : r.length = 4)
    {masks : List Nat} (cert : refutesDeletions p r masks = true) : accepts p = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨q,sz,sub,h0,h1⟩ := (accepts_iff_common_subclauses wide).mp accepted r hr (by omega)
  have omitted : ∃ l ∈ r, l ∉ q := by
    classical
    by_contra all
    have cap : r.length ≤ q.length := (old_row_shape wide hr).1.length_le_of_subset (fun l hl => by
      by_contra absent
      exact all ⟨l,hl,absent⟩)
    omega
  obtain ⟨l,hl,absent⟩ := omitted
  obtain ⟨m,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert l hl)
  obtain ⟨holds,misses⟩ := Bool.and_eq_true_iff.mp test
  have model : q.eval m.testBit = true := (Bool.or_eq_true_iff.mp holds).elim (h0 _) (h1 _)
  obtain ⟨a,ha,hit⟩ := (Clause.eval_eq_true_iff ..).mp model
  have remaining : a ∈ removeLiteral r l := List.mem_filter.mpr ⟨sub ha,by
    have ne : a ≠ l := fun eq => absent (eq ▸ ha)
    simpa using ne⟩
  have good := (Clause.eval_eq_true_iff ..).mpr ⟨a,remaining,hit⟩
  simp [good] at misses

private def cycleWitness (v : Nat) : List Nat :=
  ([[60,12,42,32],[24,17,29,9],[57,43,50,26],[65,17,80,83],[2,35,32,38],
    [12,78,73,69],[17,20,26,2]] : List (List Nat)).getD v []

private theorem signedCycle_rejected (v : Nat) (small : v < 7) : accepts (WidthThreeProjection.signedCycle,v) = false := by
  let p : BoundedPivot.Input := (WidthThreeProjection.signedCycle,v)
  let r := ((WidthThreeProjection.candidate p).find? (fun q => !WidthThreeProjection.short q)).getD []
  have certificate : r ∈ WidthThreeProjection.candidate p ∧ r.length = 4 ∧
      refutesDeletions p r (cycleWitness v) = true := by
    dsimp only [r,p]
    interval_cases v <;> decide +kernel
  have width (q : Clause Nat) (hq : q ∈ p.1) : q.length ≤ 3 :=
    of_decide_eq_true (List.all_eq_true.mp
      (show WidthThreeProjection.signedCycle.all (fun q => decide (q.length ≤ 3)) = true by decide +kernel) q hq)
  exact rejects_of_deletions width certificate.1 certificate.2.1 certificate.2.2

theorem signedCycle_stops : pick WidthThreeProjection.signedCycle = none ∧
    probeThree WidthThreeProjection.signedCycle = none := by
  have old := WidthThreeProjection.signedCycle_stops
  have no : pick WidthThreeProjection.signedCycle = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    have small : v < 7 := of_decide_eq_true (List.all_eq_true.mp
      (show WidthThreeProjection.signedCycle.distinctVars.all (fun w => decide (w < 7)) = true by decide +kernel) v hv)
    simp [signedCycle_rejected v small]
  have one : step WidthThreeProjection.signedCycle = WidthThreeProjection.signedCycle := by simp [step,no]
  have stay : close WidthThreeProjection.signedCycle = WidthThreeProjection.signedCycle := by
    rw [close,Function.iterate_fixed one]
  refine ⟨no,?_⟩
  rw [probeThree,old.2.2.2]
  simp only [Option.elim_none,attempt,old.1,stay]
  decide +kernel

end CanonicalResidual.PhaseSubclause

#print axioms CanonicalResidual.PhaseSubclause.frameExample_two_witnesses
#print axioms CanonicalResidual.PhaseSubclause.rescued_new
#print axioms CanonicalResidual.PhaseSubclause.signedCycle_stops
