import ResidualIncidencePhaseIdentificationNative
import ResidualIncidencePhaseIdentificationCut

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (mentions narrow narrow_exact)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (localRows sharedRows eligiblePair pairs)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase (Hits)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 1950000

def aSide : Clause' := [(10,true),(11,true)]

def bSide : Clause' := [(12,true),(13,true)]

def bodies : Rows :=
  ((0,true)::aSide) :: ((1,true)::aSide) :: ((0,false)::bSide) :: ((1,false)::bSide) :: []

def guards : Rows :=
  [[(10,false),(20,false)],[(11,false),(21,false)],[(12,false),(22,false)],[(13,false),(23,false)]]

def pins : Rows := [[(20,true)],[(21,true)],[(22,true)],[(23,true)]]

def twins : Rows := bodies ++ guards

def forced : Rows := twins ++ pins

def independent : Rows :=
  [[(0,true),(10,true),(11,true)],[(1,true),(10,true),(14,true)],
   [(0,false),(12,true),(13,true)],[(1,false),(12,true),(15,true)]]

private def Matches (f : Rows) : Prop := f = twins ∨ f = forced

private theorem fixture_width {f : Rows} (matched : Matches f) : ∀ r ∈ f,r.length ≤ 3 := by
  have twinsWidth : narrow twins = true := by decide +kernel
  have forcedWidth : narrow forced = true := by decide +kernel
  rcases matched with rfl | rfl
  · exact (narrow_exact _).mp twinsWidth
  · exact (narrow_exact _).mp forcedWidth

private theorem prepared_width {f : Rows} {x y : Nat} (w : ∀ r ∈ f,r.length ≤ 3) :
    ∀ p q r, r ∈ (prepare f x y).1 ++ phase p q (prepare f x y).2 → r.length ≤ 2 := by
  intro p q r hr
  rcases List.mem_append.mp hr with frame | panel
  · exact of_decide_eq_true (List.mem_filter.mp frame).2
  · exact banks_binary w _ _ _ _ _ panel

private theorem twins_cells {f : Rows} (matched : Matches f) :
    (prepare f 0 1).2 = (([aSide,aSide],[aSide,bSide]),([aSide,bSide],[bSide,bSide])) := by
  rcases matched with rfl | rfl <;> exact beq_iff_eq.mp (by decide +kernel)

private theorem twins_certified {f : Rows} (matched : Matches f) :
    canIdentify (prepare f 0 1) false = true := by
  apply (phase_cover_exact (prepared_width (fixture_width matched))).mpr
  rintro a _ ⟨p,q,holds⟩
  have shape := twins_cells matched
  cases p <;> cases q
  · exact ⟨false,by simpa [signedValue] using holds⟩
  · refine ⟨false,?_⟩
    have both : aSide.eval a = true ∧ bSide.eval a = true := by
      simpa [shape,phase,Bool.and_eq_true_iff] using holds
    simpa [shape,phase,signedValue] using both.1
  · refine ⟨false,?_⟩
    have both : aSide.eval a = true ∧ bSide.eval a = true := by
      simpa [shape,phase,Bool.and_eq_true_iff] using holds
    simpa [shape,phase,signedValue] using both.1
  · exact ⟨true,by simpa [signedValue] using holds⟩

theorem both_old_single_projections_refuse :
    WidthDescent.offer twins 0 = none ∧ WidthDescent.offer twins 1 = none := by decide +kernel

theorem old_entry_misses_both :
    WidthDescent.solve twins = none ∧ WidthDescent.solve forced = none := by decide +kernel

private theorem takes_twins {f : Rows} (matched : Matches f) :
    next f = some (identify f 0 1 false) := by
  have head : (pairs f).take 2 = [(0,0),(0,1)] := by rcases matched with rfl | rfl <;> decide +kernel
  have allowed : eligiblePair f 0 1 = true := by rcases matched with rfl | rfl <;> decide +kernel
  have fold : offer f 0 1 = some (identify f 0 1 false) := by
    simp [offer,allowed,chooseFlip,twins_certified matched]
  have same : offer f 0 0 = none := by simp [offer,eligiblePair]
  cases listed : pairs f with
  | nil => simp [listed] at head
  | cons p rest =>
    cases rest with
    | nil => simp [listed] at head
    | cons q rem =>
      have shape : [p,q] = [(0,0),(0,1)] := by
        rw [listed] at head
        exact head
      have hp : p = (0,0) := (List.cons.inj shape).1
      have hq : q = (0,1) := (List.cons.inj (List.cons.inj shape).2).1
      rw [hp,hq] at listed
      simp [next,listed,same,fold]

private theorem twins_cut {f : Rows} (matched : Matches f) : Hits (identify f 0 1 false) 0 := by
  have check : (identify f 0 1 false).all (fun r => decide (2 < r.length → 0 ∈ r.map Prod.fst)) = true := by
    rcases matched with rfl | rfl <;> decide +kernel
  intro r hr big
  exact (of_decide_eq_true (List.all_eq_true.mp check r hr)) big

private theorem twins_ready {f : Rows} (matched : Matches f) : (solve f).isSome = true :=
  solve_decides_after_first_cut (takes_twins matched) (fixture_width matched) ⟨0,twins_cut matched⟩

private def obstruction (flip : Bool) (n : Nat) : Bool :=
  if flip then n == 12 else n == 13 || n == 14

theorem distinct_tails_refuse_both_signs (flip : Bool) :
    canIdentify (prepare independent 0 1) flip = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have width : ∀ r ∈ independent,r.length ≤ 3 := (narrow_exact _).mp (by decide +kernel)
  have verified := (phase_cover_exact (prepared_width width)).mp yes
  have common : ((prepare independent 0 1).1).eval (obstruction flip) = true := by cases flip <;> decide +kernel
  have old : ∃ p q, (phase p q (prepare independent 0 1).2).eval (obstruction flip) = true := by
    cases flip
    · exact ⟨true,false,by decide +kernel⟩
    · exact ⟨true,true,by decide +kernel⟩
  obtain ⟨p,found⟩ := verified (obstruction flip) common old
  have bad : (phase p (signedValue p flip) (prepare independent 0 1).2).eval (obstruction flip) = false := by
    cases p <;> cases flip <;> decide +kernel
  exact Bool.false_ne_true (bad.symm.trans found)

private def easyValue (n : Nat) : Bool := n == 10 || n == 12

theorem twins_solve_sat : solve twins = some true := by
  have ready := twins_ready (f := twins) (Or.inl rfl)
  have sat : twins ∈ ThreeSAT := ⟨fixture_width (Or.inl rfl),easyValue,by decide +kernel⟩
  cases result : solve twins with
  | none => simp [result] at ready
  | some b => rw [(solve_exact result).mpr sat]

private theorem forced_unsat : forced ∉ ThreeSAT := by
  rintro ⟨_,a,model⟩
  have held := (CNF.eval_eq_true_iff ..).mp model
  have z20 : a 20 = true := by simpa [Clause.eval_cons,Literal.eval] using held [(20,true)] (by decide)
  have z21 : a 21 = true := by simpa [Clause.eval_cons,Literal.eval] using held [(21,true)] (by decide)
  have z22 : a 22 = true := by simpa [Clause.eval_cons,Literal.eval] using held [(22,true)] (by decide)
  have z23 : a 23 = true := by simpa [Clause.eval_cons,Literal.eval] using held [(23,true)] (by decide)
  have a10 : a 10 = false := by simpa [Clause.eval_cons,Literal.eval,z20] using held [(10,false),(20,false)] (by decide)
  have a11 : a 11 = false := by simpa [Clause.eval_cons,Literal.eval,z21] using held [(11,false),(21,false)] (by decide)
  have a12 : a 12 = false := by simpa [Clause.eval_cons,Literal.eval,z22] using held [(12,false),(22,false)] (by decide)
  have a13 : a 13 = false := by simpa [Clause.eval_cons,Literal.eval,z23] using held [(13,false),(23,false)] (by decide)
  have positive := held [(0,true),(10,true),(11,true)] (by decide)
  have negative := held [(0,false),(12,true),(13,true)] (by decide)
  cases at0 : a 0
  · simp [Clause.eval_cons,Literal.eval,at0,a10,a11] at positive
  · simp [Clause.eval_cons,Literal.eval,at0,a12,a13] at negative

theorem twins_solve_unsat : solve forced = some false := by
  have ready := twins_ready (f := forced) (Or.inr rfl)
  cases result : solve forced with
  | none => simp [result] at ready
  | some b =>
    have no : ¬ b = true := fun yes => forced_unsat ((solve_exact result).mp yes)
    rw [Bool.eq_false_of_not_eq_true no]

#print axioms both_old_single_projections_refuse
#print axioms old_entry_misses_both
#print axioms distinct_tails_refuse_both_signs
#print axioms twins_solve_sat
#print axioms twins_solve_unsat

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Controls
