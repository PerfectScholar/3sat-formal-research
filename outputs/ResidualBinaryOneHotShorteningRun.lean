import ResidualBinaryOneHotShortening

namespace CanonicalResidual.BinaryOneHotShortening

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

local notation "priorSolve" => CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve

set_option maxRecDepth 19500
set_option maxHeartbeats 2100000
attribute [local irreducible] CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve narrow

def tall (r : Row) : Nat := if r.length = 3 then 1 else 0
def count (f : Rows) : Nat := (f.map tall).sum

theorem row_count (o : Oracle) (r : Row) :
    tall (shorten o r) ≤ tall r ∧ (tall (shorten o r) = tall r → shorten o r = r) := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try exact ⟨le_rfl,fun _ => rfl⟩
  cases a : one o x y z <;> cases b : one o y x z <;> cases c : one o z x y <;>
    simp_all [shorten,pick,tall]

theorem count_map (o : Oracle) (f : Rows) :
    count (f.map (shorten o)) ≤ count f ∧
      (count (f.map (shorten o)) = count f → f.map (shorten o) = f) := by
  induction f with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons r rest ih =>
    have localRow := row_count o r
    change tall (shorten o r) + count (rest.map (shorten o)) ≤ tall r + count rest ∧
      (tall (shorten o r) + count (rest.map (shorten o)) = tall r + count rest → _)
    refine ⟨Nat.add_le_add localRow.1 ih.1,fun same => ?_⟩
    have first := localRow.1
    have last := ih.1
    exact congrArg₂ List.cons (localRow.2 (by omega)) (ih.2 (by omega))

theorem count_le_rows (f : Rows) : count f ≤ f.length := by
  induction f with
  | nil => exact le_rfl
  | cons r rs ih =>
    have bound : tall r ≤ 1 := by unfold tall; split <;> decide
    change tall r + count rs ≤ rs.length + 1
    omega

theorem sweep_decreases {f : Rows} (changed : sweep f ≠ f) : count (sweep f) < count f := by
  have step := count_map (build (base f)) f
  exact Nat.lt_of_le_of_ne step.1 (fun h => changed (step.2 h))

abbrev State := Bool × Rows

def tick (s : State) : State :=
  if s.1 then s else
    let next := sweep s.2
    (next == s.2,next)

def run (f : Rows) : Rows := (tick^[f.length] (false,f)).2

theorem tick_projection (s : State) (done : s.1 = true → sweep s.2 = s.2) :
    (tick s).2 = sweep s.2 ∧ ((tick s).1 = true → sweep (tick s).2 = (tick s).2) := by
  rcases s with ⟨mark,f⟩
  cases mark
  · constructor
    · rfl
    · intro stop
      have fixed : sweep f = f := beq_iff_eq.mp stop
      exact congrArg sweep fixed
  · have fixed := done rfl
    exact ⟨fixed.symm,fun _ => fixed⟩

theorem tick_iterate (f : Rows) (k : Nat) :
    (tick^[k] (false,f)).2 = sweep^[k] f ∧
      ((tick^[k] (false,f)).1 = true → sweep (tick^[k] (false,f)).2 = (tick^[k] (false,f)).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have next := tick_projection _ ih.2
    exact ⟨next.1.trans (congrArg sweep ih.1),next.2⟩

theorem run_projection (f : Rows) : run f = sweep^[f.length] f := (tick_iterate f f.length).1

theorem run_fixed (f : Rows) : sweep (run f) = run f := by
  have bound (k : Nat) (g : Rows) (size : count g ≤ k) : sweep (sweep^[k] g) = (sweep^[k] g) := by
    induction k generalizing g with
    | zero =>
      by_contra different
      have less := sweep_decreases (f := g) different
      omega
    | succ k ih =>
      by_cases fixed : sweep g = g
      · simpa only [Function.iterate_fixed fixed] using fixed
      · have less := sweep_decreases fixed
        rw [Function.iterate_succ_apply]
        exact ih (sweep g) (by omega)
  rw [run_projection]
  exact bound f.length f (count_le_rows f)

theorem run_exact (f : Rows) (a : Nat → Bool) : (run f).eval a = f.eval a := by
  rw [run_projection]
  generalize f.length = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',sweep_exact,ih]

theorem run_width {f : Rows} {k : Nat} (width : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ run f,r.length ≤ k := by
  rw [run_projection]
  generalize f.length = n
  induction n with
  | zero => exact width
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro r hr
    obtain ⟨before,used,rfl⟩ := List.mem_map.mp hr
    exact (row_sublist _ _).length_le.trans (ih _ used)

private theorem map_fixed_row {f : Rows} {step : Row → Row} (fixed : f.map step = f) :
    ∀ r ∈ f,step r = r := by
  induction f with
  | nil => simp
  | cons s rest ih =>
    intro r hr
    obtain ⟨lead,tail⟩ := List.cons.inj fixed
    rcases List.mem_cons.mp hr with same | later
    · exact same.symm ▸ lead
    · exact ih tail r later

theorem live_at_fixpoint {f : Rows} {x y z : Lit} (used : [x,y,z] ∈ run f) :
    Exclusive (base (run f)) x y z ∧ Exclusive (base (run f)) y x z ∧
      Exclusive (base (run f)) z x y := by
  let g := base (run f)
  have same : pick (build g) x y z = [x,y,z] := map_fixed_row (run_fixed f) _ used
  have lengthEq := congrArg List.length same
  have phases : one (build g) x y z = true ∧ one (build g) y x z = true ∧
      one (build g) z x y = true := by
    cases h₁ : one (build g) x y z <;> cases h₂ : one (build g) y x z <;>
      cases h₃ : one (build g) z x y <;> simp_all [pick]
  exact ⟨(one_exact (base_width _) ..).mp phases.1,(one_exact (base_width _) ..).mp phases.2.1,
    (one_exact (base_width _) ..).mp phases.2.2⟩

theorem fixed_row_obstruction {f : Rows} {x y z : Lit} (used : [x,y,z] ∈ run f) :
    ¬ ProjectedBinary (base (run f)) x y z := by
  obtain ⟨first,second,third⟩ := live_at_fixpoint used
  intro summary
  have evidence := (exact_binary_boundary (base_width _) x y z).mp summary
  rcases evidence with h | h | h
  · exact Bool.false_ne_true (h.symm.trans ((one_exact (base_width _) ..).mpr first))
  · exact Bool.false_ne_true (h.symm.trans ((one_exact (base_width _) ..).mpr second))
  · exact Bool.false_ne_true (h.symm.trans ((one_exact (base_width _) ..).mpr third))

def allBinary (f : Rows) : Bool := f.all fun r => decide (r.length ≤ 2)

def dispatch (f : Rows) : Option Bool :=
  if allBinary f then some (TwoSAT.solve f) else priorSolve f

def solve (f : Rows) : Option Bool :=
  if narrow f then (dispatch (run f)).orElse (fun _ => priorSolve f) else priorSolve f

theorem dispatch_exact {f : Rows} {b : Bool} (h : dispatch f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases binary : allBinary f = true
  · have same : TwoSAT.solve f = b := Option.some.inj (by simpa only [dispatch,ite_eq_left binary] using h)
    have thin (r : Row) (hr : r ∈ f) : r.length ≤ 2 :=
      decide_eq_true_eq.mp (List.all_eq_true.mp binary r hr)
    have wide (r : Row) (hr : r ∈ f) : r.length ≤ 3 := (thin r hr).trans (by decide)
    change b = true ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    rw [← same,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin,and_iff_right wide]
  · exact CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve_exact (by simpa only [dispatch,ite_eq_right binary] using h)

theorem solve_exact {f : Rows} {b : Bool} (h : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases wide : narrow f = true
  · cases d : dispatch (run f) with
    | none =>
      exact CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve_exact (by simpa only [solve,ite_eq_left wide,d,Option.orElse_none] using h)
    | some c =>
      have got : some c = some b := by simpa only [solve,ite_eq_left wide,d,Option.orElse_some] using h
      have width := (narrow_exact _).mp wide
      refine (dispatch_exact (d.trans got)).trans ?_
      change ((∀ r ∈ run f,r.length ≤ 3) ∧ (run f).Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rw [and_iff_right (run_width width),and_iff_right width]
      simp only [CNF.Satisfiable,run_exact]
  · exact CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve_exact (by simpa only [solve,ite_eq_right wide] using h)

theorem solve_retains {f : Rows} {b : Bool} (old : priorSolve f = some b) : solve f = some b := by
  by_cases wide : narrow f = true
  · cases h : dispatch (run f) with
    | none => simpa only [solve,ite_eq_left wide,h,Option.orElse_none] using old
    | some c =>
      have now : solve f = some c := by simp only [solve,ite_eq_left wide,h,Option.orElse_some]
      have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact now).trans (CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve_exact old).symm)
      exact same ▸ now
  · simpa only [solve,ite_eq_right wide] using old

#print axioms sweep_decreases
#print axioms run_fixed
#print axioms run_exact
#print axioms fixed_row_obstruction
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.BinaryOneHotShortening
