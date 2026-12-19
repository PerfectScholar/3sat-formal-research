import ResidualLiteralSelectorNative
import ResidualPhaseSubclauseExamples
import ResidualHornOrientation

namespace CanonicalResidual.LiteralSelector

open Cslib.Logic.PL

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def overlapping : CNF Nat :=
  [[(0,true),(2,true),(3,true)],[(0,true),(1,false),(4,true)],
   [(0,false),(4,true),(5,true)],[(0,false),(1,true),(2,true)]]

def wideRow : Clause Nat := [(2,true),(3,true),(4,true),(5,true)]

theorem overlapping_shortens_before_expansion : accepts (overlapping,0) (1,true) = true ∧
    output (overlapping,0) (1,true) = [[(1,true),(2,true),(3,true)],[(1,false),(4,true),(5,true)]] ∧
    wideRow ∈ PhaseSubclause.candidate (overlapping,0) ∧ PhaseSubclause.accepts (overlapping,0) = false := by
  decide +kernel

theorem overlapping_models : ∃ a : Nat → Bool, (BoundedPivot.phase (overlapping,0) false).eval a = true ∧
    (BoundedPivot.phase (overlapping,0) true).eval a = true :=
  ⟨fun v => v == 2 || v == 4,by decide +kernel⟩

theorem overlapping_collective_refutation :
    Probe.scan 0 (AffineCertificate.assumptions wideRow ++ output (overlapping,0) (1,true)) = true := by
  decide +kernel

def recovered : CNF Nat :=
  [[(1,false),(3,true),(5,false)],[(0,true),(4,true),(6,false)],[(1,false),(5,true),(6,false)],
   [(0,false),(2,true),(3,false)],[(0,true),(2,false),(5,true)],[(1,true),(2,true),(4,false)],
   [(1,false),(3,true),(4,false)],[(0,false),(4,false),(6,true)],[(2,false),(4,false),(5,false)],
   [(1,true),(3,false),(5,true)],[(2,true),(3,false),(6,true)],[(0,true),(3,true),(6,false)],
   [(2,true),(3,true),(5,true)],[(1,true),(4,true),(5,false)]]

private def majorityMasks (v : Nat) : Nat × Nat × Nat :=
  ([(0,52,84),(0,20,24),(1,32,72),(4,32,66),(0,65,68),(5,10,16),(0,9,12)] : List (Nat × Nat × Nat)).getD v (0,0,0)

private theorem recovered_range {v : Nat} (used : v ∈ recovered.distinctVars) : v < 7 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show recovered.distinctVars.all (fun v => decide (v < 7)) = true by decide +kernel) v used)

private theorem recovered_earlier : ContextualBinaryPivot.probeThree recovered = none := by
  have old : GuardSupport.SourceProjection.probeThree recovered = none := by decide +kernel
  have no : ContextualBinaryPivot.pick recovered = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    have small := recovered_range hv
    have refuses : ContextualBinaryPivot.summary (recovered,v) = none := by
      apply TerminalCertificate.checked_none (a := (majorityMasks v).1.testBit)
        (b := (majorityMasks v).2.1.testBit) (c := (majorityMasks v).2.2.testBit)
      interval_cases v <;> decide +kernel
    simp [refuses]
  have one : ContextualBinaryPivot.step recovered = recovered := by simp [ContextualBinaryPivot.step,no]
  have stay : ContextualBinaryPivot.close recovered = recovered := by
    rw [ContextualBinaryPivot.close,Function.iterate_fixed one]
  simp only [ContextualBinaryPivot.probeThree,old,Option.elim_none,ContextualBinaryPivot.attempt,stay]
  decide +kernel

private def missedRows (v : Nat) : Clause Nat × List Nat :=
  ([([(4,true),(6,false),(2,true),(3,false)],[88,8,76,64]),
    ([(2,true),(4,false),(5,true),(6,false)],[84,64,120,24]),
    ([(0,false),(3,false),(4,false),(5,false)],[122,51,41,25]),
    ([(0,true),(6,false),(1,true),(5,true)],[69,4,66,96]),
    ([(0,true),(6,false),(1,true),(2,true)],[65,0,74,68]),
    ([(1,false),(6,false),(2,false),(4,false)],[85,23,90,78]),
    ([(0,false),(4,false),(1,false),(5,true)],[18,3,17,51])] : List (Clause Nat × List Nat)).getD v ([],[])

private def refutes (p : BoundedPivot.Input) (r : Clause Nat) (ms : List Nat) : Bool :=
  r.all fun l => ms.any fun m =>
    ((ContextualBinaryPivot.withFrame p false).eval m.testBit ||
     (ContextualBinaryPivot.withFrame p true).eval m.testBit) && !(PhaseSubclause.removeLiteral r l).eval m.testBit

private theorem recovered_rejects (v : Nat) (small : v < 7) : PhaseSubclause.accepts (recovered,v) = false := by
  let p : BoundedPivot.Input := (recovered,v)
  let r := (missedRows v).1
  have facts : r ∈ WidthThreeProjection.candidate p ∧ r.length = 4 ∧ refutes p r (missedRows v).2 = true := by
    dsimp only [r,p]
    interval_cases v <;> decide +kernel
  have wide (q : Clause Nat) (used : q ∈ p.1) : q.length ≤ 3 := by
    exact of_decide_eq_true (List.all_eq_true.mp
      (show recovered.all (fun r => decide (r.length ≤ 3)) = true by decide +kernel) q used)
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨q,qSize,sub,h₀,h₁⟩ := (PhaseSubclause.accepts_iff_common_subclauses wide).mp pass r facts.1 (by omega)
  have omitted : ∃ l ∈ r, l ∉ q := by
    classical
    by_contra all
    have cap := (PhaseSubclause.old_row_shape wide facts.1).1.length_le_of_subset
      (show r ⊆ q from fun l hl => by by_contra absent; exact all ⟨l,hl,absent⟩)
    omega
  obtain ⟨l,hl,missing⟩ := omitted
  obtain ⟨m,_,tested⟩ := List.any_eq_true.mp (List.all_eq_true.mp facts.2.2 l hl)
  obtain ⟨ok,miss⟩ := Bool.and_eq_true_iff.mp tested
  obtain ⟨a,ha,good⟩ := (Clause.eval_eq_true_iff ..).mp ((Bool.or_eq_true_iff.mp ok).elim (h₀ _) (h₁ _))
  have seen : a ∈ PhaseSubclause.removeLiteral r l := List.mem_filter.mpr ⟨sub ha,by
    have different : a ≠ l := fun equal => missing (equal ▸ ha)
    simpa using different⟩
  have hit := (Clause.eval_eq_true_iff ..).mpr ⟨a,seen,good⟩
  simp [hit] at miss

theorem recovered_previous : PhaseSubclause.probeThree recovered = none := by
  have bounded : WidthThreeProjection.pick recovered = none := by decide +kernel
  have next : WidthThreeProjection.step recovered = recovered := by simp [WidthThreeProjection.step,bounded]
  have stay : WidthThreeProjection.close recovered = recovered := by
    rw [WidthThreeProjection.close,Function.iterate_fixed next]
  have uniform : UniformAutarky.step recovered false = recovered := by decide +kernel
  have smaller : WidthThreeProjection.probeThree recovered = none := by
    rw [WidthThreeProjection.probeThree,recovered_earlier]
    simp only [Option.elim_none,WidthThreeProjection.attempt,uniform,stay]
    decide +kernel
  have no : PhaseSubclause.pick recovered = none := by
    apply List.find?_eq_none.mpr
    intro v hv
    simp [recovered_rejects v (recovered_range hv)]
  have unchanged : PhaseSubclause.step recovered = recovered := by simp [PhaseSubclause.step,no]
  have rest : PhaseSubclause.close recovered = recovered := by
    rw [PhaseSubclause.close,Function.iterate_fixed unchanged]
  rw [PhaseSubclause.probeThree,smaller]
  simp only [Option.elim_none,PhaseSubclause.attempt,uniform,rest]
  decide +kernel

theorem recovered_new : close recovered = [] ∧ probeThree recovered = some true := by
  have zero : close recovered = [] := by decide +kernel
  exact ⟨zero,by rw [probeThree,zero]; decide +kernel⟩

private def conflicts (p : BoundedPivot.Input) (u : Nat) (pair : Nat × Nat) : Bool :=
  (pair.1.testBit u == pair.2.testBit u) &&
  (((ContextualBinaryPivot.withFrame p false).eval pair.1.testBit &&
      !(BoundedPivot.phase p true).eval pair.1.testBit) &&
   ((ContextualBinaryPivot.withFrame p true).eval pair.2.testBit &&
      !(BoundedPivot.phase p false).eval pair.2.testBit))

private theorem conflicts_reject {p : BoundedPivot.Input} {s : Literal Nat} {pair : Nat × Nat}
    (width : ∀ r ∈ p.1, r.length ≤ 3) (evidence : conflicts p s.1 pair = true) : accepts p s = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have main := Bool.and_eq_true_iff.mp evidence
  have same := beq_iff_eq.mp main.1
  have sides := Bool.and_eq_true_iff.mp main.2
  obtain ⟨low,noHigh⟩ := Bool.and_eq_true_iff.mp sides.1
  obtain ⟨high,noLow⟩ := Bool.and_eq_true_iff.mp sides.2
  have sign : s.eval pair.1.testBit = s.eval pair.2.testBit := by simp [Literal.eval,same]
  have parts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2
  have lowFrame := Bool.and_eq_true_iff.mp (by simpa only [ContextualBinaryPivot.withFrame,CNF.eval_append] using low :
    ((ContextualBinaryPivot.frame p).eval pair.1.testBit && (BoundedPivot.phase p false).eval pair.1.testBit) = true)
  have highFrame := Bool.and_eq_true_iff.mp (by simpa only [ContextualBinaryPivot.withFrame,CNF.eval_append] using high :
    ((ContextualBinaryPivot.frame p).eval pair.2.testBit && (BoundedPivot.phase p true).eval pair.2.testBit) = true)
  cases choice : s.eval pair.1.testBit
  · have result := (test_spec width s false).mp parts.1 _ (sign.symm.trans choice) highFrame.1 highFrame.2
    simp [result] at noLow
  · have result := (test_spec width s true).mp parts.2 _ choice lowFrame.1 lowFrame.2
    simp [result] at noHigh

private def cyclePairs (v : Nat) : List (Nat × Nat) :=
  ([[(12,0),(12,46)],[(16,64),(16,29)],[(41,8),(41,51)],[(17,80),(65,83)],
    [(2,32),(35,38)],[(0,65),(66,80)],[(1,2),(4,32)]] : List (List (Nat × Nat))).getD v []

theorem signedCycle_fixed : pick WidthThreeProjection.signedCycle = none := by
  let f := WidthThreeProjection.signedCycle
  have inside (v : Nat) (h : v ∈ f.distinctVars) : v < 7 := of_decide_eq_true (List.all_eq_true.mp
    (show WidthThreeProjection.signedCycle.distinctVars.all (fun x => decide (x < 7)) = true by decide +kernel) v h)
  have width : ∀ r ∈ f, r.length ≤ 3 := fun r hr => of_decide_eq_true (List.all_eq_true.mp
    (show WidthThreeProjection.signedCycle.all (fun r => decide (r.length ≤ 3)) = true by decide +kernel) r hr)
  have cert : ∀ v u : Fin 7, u ≠ v → ((cyclePairs v.val).any fun pair =>
    conflicts (WidthThreeProjection.signedCycle,v.val) u.val pair) = true := by decide +kernel
  unfold pick
  split
  · apply List.find?_eq_none.mpr
    intro v hv
    cases taken : pickSelector (f,v) with
    | none => simp
    | some s =>
      obtain ⟨used,works⟩ := pickSelector_spec taken
      have apart : s.1 ≠ v := bne_iff_ne.mp (Bool.and_eq_true_iff.mp works).1
      let vp : Fin 7 := ⟨v,inside v hv⟩
      let u : Fin 7 := ⟨s.1,inside _ (CNF.mem_distinctVars.mpr used)⟩
      obtain ⟨pair,_,witness⟩ := List.any_eq_true.mp (cert vp u (fun equal => apart (congrArg Fin.val equal)))
      have bad := conflicts_reject (p := (f,v)) (s := s) width witness
      exact Bool.false_ne_true (bad.symm.trans works) |>.elim
  · rfl

theorem signedCycle_unknown : probeThree WidthThreeProjection.signedCycle = none := by
  have stay : step WidthThreeProjection.signedCycle = WidthThreeProjection.signedCycle := by simp [step,signedCycle_fixed]
  have all : close WidthThreeProjection.signedCycle = WidthThreeProjection.signedCycle := by
    rw [close,Function.iterate_fixed stay]
  simp [probeThree,after,all,PhaseSubclause.signedCycle_stops.2]

theorem signedCycle_horn : PhaseJoin.Cofactor.HornBlock.Orientation.decideHorn
    WidthThreeProjection.signedCycle = some true := by
  decide +kernel

end CanonicalResidual.LiteralSelector

#print axioms CanonicalResidual.LiteralSelector.overlapping_shortens_before_expansion
#print axioms CanonicalResidual.LiteralSelector.recovered_new
#print axioms CanonicalResidual.LiteralSelector.signedCycle_unknown
#print axioms CanonicalResidual.LiteralSelector.signedCycle_horn
