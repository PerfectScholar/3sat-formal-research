import ResidualBinaryHeadBundlesStep

namespace CanonicalResidual.BinaryHeadBundles

open Cslib.Logic.PL Cslib.Complexity
open BinaryOneHotShortening (State tall count count_le_rows)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 1900000
attribute [local irreducible] BinaryOneHotShortening.solve narrow

private theorem row_count (data : Ready) (r : Row) :
    tall (compress data r) ≤ tall r ∧ (tall (compress data r) = tall r → compress data r = r) := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rs⟩⟩⟩⟩
  all_goals try exact ⟨le_rfl,fun _ => rfl⟩
  simp only [compress]
  split
  · simp [tall]
  · split
    · simp [tall]
    · split
      · simp [tall]
      · exact BinaryOneHotShortening.row_count _ _

private theorem count_map (data : Ready) (f : Rows) :
    count (f.map (compress data)) ≤ count f ∧
      (count (f.map (compress data)) = count f → f.map (compress data) = f) := by
  induction f with
  | nil => exact ⟨le_rfl,fun _ => rfl⟩
  | cons r rest ih =>
    have localRow := row_count data r
    change tall (compress data r) + count (rest.map (compress data)) ≤ tall r + count rest ∧
      (tall (compress data r) + count (rest.map (compress data)) = tall r + count rest → _)
    refine ⟨Nat.add_le_add localRow.1 ih.1,fun same => ?_⟩
    have first := localRow.1
    have last := ih.1
    exact congrArg₂ List.cons (localRow.2 (by omega)) (ih.2 (by omega))

theorem sweep_decreases {f : Rows} (changed : sweep f ≠ f) : count (sweep f) < count f := by
  have step := count_map (ready f) f
  exact Nat.lt_of_le_of_ne step.1 (fun h => changed (step.2 h))

def tick (s : State) : State :=
  if s.1 then s else let next := sweep s.2; (next == s.2,next)

def run (f : Rows) : Rows := (tick^[f.length] (false,f)).2

private theorem tick_projection (s : State) (done : s.1 = true → sweep s.2 = s.2) :
    (tick s).2 = sweep s.2 ∧ ((tick s).1 = true → sweep (tick s).2 = (tick s).2) := by
  rcases s with ⟨mark,f⟩
  cases mark
  · exact ⟨rfl,fun stop => congrArg sweep (beq_iff_eq.mp stop)⟩
  · have fixed := done rfl
    exact ⟨fixed.symm,fun _ => fixed⟩

private theorem tick_iterate (f : Rows) (k : Nat) :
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
    exact (compress_sublist ..).length_le.trans (ih _ used)

def solve (f : Rows) : Option Bool :=
  if narrow f then (BinaryOneHotShortening.solve (run f)).orElse (fun _ => BinaryOneHotShortening.solve f)
  else BinaryOneHotShortening.solve f

theorem solve_exact {f : Rows} {b : Bool} (h : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases wide : narrow f = true
  · cases d : BinaryOneHotShortening.solve (run f) with
    | none =>
      exact BinaryOneHotShortening.solve_exact (by simpa only [solve,ite_eq_left wide,d,Option.orElse_none] using h)
    | some c =>
      have got : some c = some b := by simpa only [solve,ite_eq_left wide,d,Option.orElse_some] using h
      have width := (narrow_exact _).mp wide
      refine (BinaryOneHotShortening.solve_exact (d.trans got)).trans ?_
      change ((∀ r ∈ run f,r.length ≤ 3) ∧ (run f).Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rw [and_iff_right (run_width width),and_iff_right width]
      simp only [CNF.Satisfiable,run_exact]
  · exact BinaryOneHotShortening.solve_exact (by simpa only [solve,ite_eq_right wide] using h)

theorem solve_retains {f : Rows} {b : Bool} (old : BinaryOneHotShortening.solve f = some b) :
    solve f = some b := by
  by_cases wide : narrow f = true
  · cases h : BinaryOneHotShortening.solve (run f) with
    | none => simpa only [solve,ite_eq_left wide,h,Option.orElse_none] using old
    | some c =>
      have now : solve f = some c := by simp only [solve,ite_eq_left wide,h,Option.orElse_some]
      have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact now).trans (BinaryOneHotShortening.solve_exact old).symm)
      exact same ▸ now
  · simpa only [solve,ite_eq_right wide] using old

#print axioms sweep_decreases
#print axioms run_fixed
#print axioms run_exact
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.BinaryHeadBundles
