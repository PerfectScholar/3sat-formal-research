import ResidualTerminalWitness

/-! A four-clause exact local projection of a blocked pivot, with a matching lower bound. -/
namespace CanonicalResidual.TerminalWitness

open Cslib.Logic.PL TerminalCertificate
open JointPhaseCover (Phases)

def lift {n : Nat} (a : Fin n → Bool) (v : Nat) : Bool :=
  if h : v < n then a ⟨v,h⟩ else false

/-- A checked finite table suffices if all formulas inspect only the listed coordinates. -/
theorem exact_of_table {n : Nat} {g : CNF Nat} {fs : Phases}
    (summaryBound : ∀ v ∈ g.vars, v < n)
    (phaseBound : ∀ f ∈ fs, ∀ v ∈ f.vars, v < n)
    (table : ∀ a : Fin n → Bool, g.eval (lift a) = phaseSat fs (lift a))
    (a : Nat → Bool) : g.eval a = true ↔ ∃ f ∈ fs, f.eval a = true := by
  let limited : Fin n → Bool := fun v => a v.val
  have onSummary : g.eval (lift limited) = g.eval a :=
    CNF.eval_congr fun v hv => by simp [lift,limited,summaryBound v hv]
  have onPhase (f : CNF Nat) (hf : f ∈ fs) : f.eval (lift limited) = f.eval a :=
    CNF.eval_congr fun v hv => by simp [lift,limited,phaseBound f hf v hv]
  have onPool : phaseSat fs (lift limited) = phaseSat fs a := by
    apply Bool.eq_iff_iff.mpr
    simp only [phaseSat_spec]
    exact ⟨fun ⟨f,hf,m⟩ => ⟨f,hf,(onPhase f hf).symm.trans m⟩,
      fun ⟨f,hf,m⟩ => ⟨f,hf,(onPhase f hf).trans m⟩⟩
  rw [← phaseSat_spec,← onSummary,table,onPool]

private abbrev pair : PairProjection.Input := (fixture,rescuedPair)

private theorem summary_names : ∀ v ∈ compactSummary.vars, v < 8 := by
  have check : compactSummary.vars.all (fun v => decide (v < 8)) = true := by decide
  exact fun v hv => of_decide_eq_true (List.all_eq_true.mp check v hv)

private theorem phase_names : ∀ f ∈ JointPivot.pool pair, ∀ v ∈ f.vars, v < 8 := by
  have check : (JointPivot.pool pair).all (fun f => f.vars.all (fun v => decide (v < 8))) = true := by
    decide
  exact fun f hf v hv => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check f hf) v hv)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem table : ∀ a : Fin 8 → Bool,
    compactSummary.eval (lift a) = phaseSat (JointPivot.pool pair) (lift a) := by
  decide +kernel

theorem compact_summary_exact (a : Nat → Bool) :
    compactSummary.eval a = true ↔ ∃ f ∈ JointPivot.pool pair, f.eval a = true :=
  exact_of_table summary_names phase_names table a

def compactOutput : CNF Nat := PairProjection.outsideRows pair ++ compactSummary

theorem compactOutput_exact (a : Nat → Bool) :
    compactOutput.eval a = true ↔ ∃ w : Nat → Bool,
      (∀ v, v ≠ rescuedPair.1 → v ≠ rescuedPair.2 → w v = a v) ∧ fixture.eval w = true := by
  have equivalence : compactOutput.eval a = true ↔ (PairProjection.project pair).eval a = true := by
    simp only [compactOutput,PairProjection.project,CNF.eval_append,Bool.and_eq_true,
      compact_summary_exact,JointPivot.pool_eval]
  exact equivalence.trans (PairProjection.project_exact pair a)

private theorem rejected_of_margin (p : PairProjection.Input)
    (lower : (PairProjection.localRows p).length + 7 ≤ JointPhaseHullPivot.cost p) :
    JointPhaseHullPivot.eligible p = false := Bool.eq_false_iff.mpr fun yes => by
  have high : JointPhaseHullPivot.cost p ≤ (PairProjection.localRows p).length := of_decide_eq_true yes
  have strict : (PairProjection.localRows p).length < (PairProjection.localRows p).length + 7 := by omega
  exact (Nat.not_lt_of_ge high) (strict.trans_le lower)

private theorem rescued_rejected : JointPhaseHullPivot.eligible pair = false :=
  rejected_of_margin (fixture,rescuedPair)
    (pair_margin (e := rescuedPair) (by decide) (by decide))

theorem rescues_blocked_pair :
    JointPhaseHullPivot.eligible pair = false ∧ (PairProjection.localRows pair).length = 16 ∧
    compactSummary.length = 4 ∧ compactOutput.length = 16 ∧ ∀ r ∈ compactOutput, r.length ≤ 3 := by
  have width : compactOutput.all (fun r => decide (r.length ≤ 3)) = true := by decide
  exact ⟨rescued_rejected,by decide,by decide,by decide,fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp width r hr)⟩

theorem compactOutput_storage :
    (∀ r ∈ compactOutput, r.Subperm fixture.flatten) ∧
      rescuedPair.1 ∉ compactOutput.vars ∧ rescuedPair.2 ∉ compactOutput.vars := by
  have rows : compactOutput.all (fun r => decide r.Nodup && r.all fixture.flatten.contains) = true := by
    decide
  refine ⟨?_,by decide,by decide⟩
  intro r hr
  have checked := List.all_eq_true.mp rows r hr
  simp only [Bool.and_eq_true] at checked
  have unique : r.Nodup := of_decide_eq_true checked.1
  exact unique.subperm fun l hl => List.contains_iff_mem.mp (List.all_eq_true.mp checked.2 l hl)

/-- Rejected assignments sharing a compatible model cannot falsify the same clause. -/
theorem clause_count_of_separated_rejections {I : Type} [DecidableEq I] (indices : Finset I)
    (g : CNF Nat) (bads : I → Nat → Bool) (rejected : ∀ i ∈ indices, g.eval (bads i) = false)
    (separate : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → ∃ m : Nat → Bool, g.eval m = true ∧
      ∀ v, bads i v = bads j v → m v = bads i v) : indices.card ≤ g.length := by
  classical
  have witness (i : I) (hi : i ∈ indices) : ∃ r ∈ g, r.eval (bads i) = false := by
    have bad := Bool.eq_false_iff.mp (rejected i hi)
    obtain ⟨r,h⟩ := not_forall.mp (mt (CNF.eval_eq_true_iff (bads i) g).mpr bad)
    exact ⟨r,(not_imp.mp h).1,Bool.eq_false_iff.mpr (not_imp.mp h).2⟩
  let choose (i : I) : Clause Nat := if h : i ∈ indices then (witness i h).choose else []
  have correct {i : I} (hi : i ∈ indices) : choose i ∈ g ∧ (choose i).eval (bads i) = false := by
    simpa [choose,hi] using (witness i hi).choose_spec
  have injective : (indices : Set I).InjOn choose := by
    intro i hi j hj same
    by_contra apart
    obtain ⟨m,model,agrees⟩ := separate i hi j hj apart
    obtain ⟨rIn,failedI⟩ := correct hi
    have failedJ := (correct hj).2
    rw [← same] at failedJ
    obtain ⟨⟨v,b⟩,literalIn,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ rIn)
    have opposite (a : Nat → Bool) (fails : (choose i).eval a = false) :
        a v = !b := by
      have different : a v ≠ b := fun correctBit => Bool.false_ne_true
        (fails.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨(v,b),literalIn,correctBit⟩))
      cases av : a v <;> cases b <;> simp_all
    have wrong := (opposite _ failedI).trans (opposite _ failedJ).symm
    have acceptedBit : m v = b := yes
    have impossible := acceptedBit.symm.trans ((agrees v wrong).trans (opposite _ failedI))
    cases b <;> simp at impossible
  exact (Finset.card_le_card_of_injOn choose
    (fun i hi => List.mem_toFinset.mpr (correct hi).1 : Set.MapsTo choose indices g.toFinset)
    injective).trans (List.toFinset_card_le _)

private def rejectCode (i : Fin 4) : Nat :=
  match i.val with
  | 0 => 1
  | 1 => 64
  | 2 => 133
  | _ => 136

private def interpolateCode (i j : Fin 4) : Nat :=
  if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 5
  else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 128 else 0

private theorem separates : ∀ i j : Fin 4, i ≠ j →
    compactSummary.eval (bits (interpolateCode i j)) = true ∧
      ∀ v : Fin 8, bits (rejectCode i) v.val = bits (rejectCode j) v.val →
        bits (interpolateCode i j) v.val = bits (rejectCode i) v.val := by decide +kernel

private theorem bits_above {p v : Nat} (small : p < 256) (large : 8 ≤ v) : bits p v = false :=
  Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) large))

theorem compactSummary_minimal (g : CNF Nat) (models : ∀ a, g.eval a = true ↔
    ∃ f ∈ JointPivot.pool pair, f.eval a = true) : 4 ≤ g.length := by
  have exactForm (a : Nat → Bool) : g.eval a = compactSummary.eval a :=
    Bool.eq_iff_iff.mpr ((models a).trans (compact_summary_exact a).symm)
  have bad : ∀ i, compactSummary.eval (bits (rejectCode i)) = false := by decide +kernel
  have low : ∀ i, rejectCode i < 256 := by decide +kernel
  have mid : ∀ i j, interpolateCode i j < 256 := by decide +kernel
  have count := clause_count_of_separated_rejections (Finset.univ : Finset (Fin 4)) g
    (fun i => bits (rejectCode i)) (fun i _ => (exactForm _).trans (bad i)) (by
      intro i _ j _ apart
      obtain ⟨good,agrees⟩ := separates i j apart
      refine ⟨bits (interpolateCode i j),(exactForm _).trans good,?_⟩
      intro v eq
      by_cases h : v < 8
      · exact agrees ⟨v,h⟩ eq
      · have large : 8 ≤ v := by omega
        rw [bits_above (mid i j) large,bits_above (low i) large])
  simpa using count

end CanonicalResidual.TerminalWitness

#print axioms CanonicalResidual.TerminalWitness.compactOutput_exact
#print axioms CanonicalResidual.TerminalWitness.rescues_blocked_pair
#print axioms CanonicalResidual.TerminalWitness.compactSummary_minimal
#print axioms CanonicalResidual.TerminalWitness.compactOutput_storage
