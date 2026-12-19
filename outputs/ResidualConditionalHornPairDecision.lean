import ResidualConditionalHornPairIndex

namespace CanonicalResidual.ConditionalHornPairs

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (clause)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2550000

namespace Prepared
export SameScopeTrim.BinaryClosure.ClosedHorn (ready ready_eval solve_exact solve_poly)
end Prepared

abbrev Decision := Nat × Rows × Rows

def tryPivot (p : List Occurrence) (v : Nat) : Option Decision :=
  let lo := branch p v false
  let hi := branch p v true
  if TwoSAT.solve lo && TwoSAT.solve hi then some (v,lo,hi) else none

def discover (p : List Occurrence) : Option Decision := (proposed p).findSome? (tryPivot p)

private theorem branch_width (p : List Occurrence) (v : Nat) (b : Bool) :
    ∀ r ∈ branch p v b,r.length ≤ 2 := by
  intro r hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  exact le_rfl

theorem try_pivot_exact (p : List Occurrence) (v : Nat) :
    tryPivot p v = some (v,branch p v false,branch p v true) ↔
      (branch p v false).Satisfiable ∧ (branch p v true).Satisfiable := by
  rw [tryPivot]
  split
  next good =>
    have bits := Bool.and_eq_true_iff.mp good
    exact ⟨fun _ => ⟨((TwoSAT.solve_eq_true_iff _).mp bits.1).2,
      ((TwoSAT.solve_eq_true_iff _).mp bits.2).2⟩,fun _ => rfl⟩
  next bad =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨l,r⟩
      exact (bad (Bool.and_eq_true_iff.mpr
        ⟨(TwoSAT.solve_eq_true_iff _).mpr ⟨branch_width p v false,l⟩,
          (TwoSAT.solve_eq_true_iff _).mpr ⟨branch_width p v true,r⟩⟩)).elim

theorem discover_complete {p : List Occurrence} (bad : ¬ (unpinned p).Satisfiable)
    (found : ∃ v,(branch p v false).Satisfiable ∧ (branch p v true).Satisfiable) :
    (discover p).isSome = true := by
  apply Bool.eq_true_of_not_eq_false
  intro missing
  have none : discover p = none := by
    cases h : discover p with
    | none => rfl
    | some d => simp [h] at missing
  obtain ⟨v,lo,hi⟩ := found
  have undetected := List.findSome?_eq_none_iff.mp none v (proposed_complete bad v lo hi)
  rw [(try_pivot_exact p v).mpr ⟨lo,hi⟩] at undetected
  contradiction

theorem discover_sound {p : List Occurrence} {d : Decision} (hit : discover p = some d) :
    d.2.1 = branch p d.1 false ∧ d.2.2 = branch p d.1 true ∧
      TwoSAT.solve d.2.1 = true ∧ TwoSAT.solve d.2.2 = true := by
  obtain ⟨_,v,_,_,picked,_⟩ := List.findSome?_eq_some_iff.mp hit
  change (if TwoSAT.solve (branch p v false) && TwoSAT.solve (branch p v true) then
    some (v,branch p v false,branch p v true) else none) = some d at picked
  split at picked
  next yes =>
    injection picked with eq
    subst d
    exact ⟨rfl,rfl,(Bool.and_eq_true_iff.mp yes).1,(Bool.and_eq_true_iff.mp yes).2⟩
  next => contradiction

def hornBranch (f : Rows) (v : Nat) (b : Bool) (board : Rows) : Bool :=
  HornSAT.solve (PolarityChange.formula (TwoSAT.assignment board) (f.restrict v b))

private theorem horn_branch_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (v : Nat) (b : Bool)
    (yes : TwoSAT.solve (branch (pack (recorded f)) v b) = true) :
    hornBranch f v b (branch (pack (recorded f)) v b) = true ↔ (f.restrict v b).Satisfiable := by
  let board := branch (pack (recorded f)) v b
  have model := TwoSAT.eval_assignment_of_satisfiable (branch_width (pack (recorded f)) v b)
    ((TwoSAT.solve_eq_true_iff board).mp yes).2
  have mask : (Orientation.checks (f.restrict v b)).eval (TwoSAT.assignment board) = true :=
    (branch_exact width v b (TwoSAT.assignment board)).symm.trans model
  have horn := (Orientation.checks_exact ..).mp mask
  rw [hornBranch,HornSAT.solve_eq_true_iff,and_iff_right horn]
  exact PolarityChange.formula_sat ..

def evaluate (f : Rows) (d : Decision) : Bool :=
  hornBranch f d.1 false d.2.1 || hornBranch f d.1 true d.2.2

def decideSplit (f : Rows) : Option Bool :=
  (discover (pack (recorded f))).map (evaluate f)

theorem decide_split_exact {f : Rows} {b : Bool} (width : ∀ r ∈ f,r.length ≤ 3)
    (yes : decideSplit f = some b) : b = true ↔ f.Satisfiable := by
  unfold decideSplit at yes
  cases hit : discover (pack (recorded f)) with
  | none => simp [hit] at yes
  | some d =>
    have result : evaluate f d = b := Option.some.inj (by simpa only [hit,Option.map_some] using yes)
    obtain ⟨lo,hi,foundLo,foundHi⟩ := discover_sound hit
    rw [← result,evaluate,Bool.or_eq_true,lo,hi]
    rw [lo] at foundLo
    rw [hi] at foundHi
    exact ((or_congr (horn_branch_exact width d.1 false foundLo)
      (horn_branch_exact width d.1 true foundHi))).trans (CNF.satisfiable_iff_restrict f d.1).symm

theorem ready_width {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ SameScopeTrim.BinaryClosure.ClosedHorn.ready f,r.length ≤ 3 := by
  intro r hr
  obtain ⟨t,used,inTable⟩ := List.mem_flatMap.mp hr
  obtain ⟨old,listed,rfl⟩ := List.mem_map.mp inTable
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp listed
  have small := SameScopeTrim.BinaryClosure.close_small (SameScopeTrim.BinaryClosure.tables_small width)
  rw [SameScopeTrim.BinaryClosure.ClosedHorn.shared_close_exact] at used
  exact (SameScopeTrim.BinaryClosure.ClosedHorn.lower_sublist ..).length_le.trans
    (by simpa only [SameScopeTrim.BinaryClosure.ClosedHorn.blocker,List.length_map] using small _ used)

def run (f : Rows) : Option Bool :=
  if narrow f then decideSplit (Prepared.ready f) else none

theorem run_exact {f : Rows} {b : Bool} (hit : run f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold run at hit
  split at hit
  next valid =>
    have width := (narrow_exact f).mp valid
    have answer := decide_split_exact (ready_width width) hit
    change b = true ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    rw [and_iff_right width]
    exact answer.trans (exists_congr (Prepared.ready_eval width))
  next => contradiction

namespace Phase
export PinnedBalancedPadding.Phases (board solve_exact solve_poly board_poly project_of_certificate board_exact)
end Phase

def phaseRecover (f : Rows) : Option Rows :=
  if run (Phase.board f) == some true then some (PinnedBalancedPadding.strip f) else none

theorem phase_recover_exact {f g : Rows} (hit : phaseRecover f = some g) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ DenseLinearPadding.home = a ∧ f.eval b = true) ↔ g.eval a = true := by
  unfold phaseRecover at hit
  split at hit
  next yes =>
    injection hit with eq
    rw [← eq]
    have accepted : run (Phase.board f) = some true := beq_iff_eq.mp yes
    obtain ⟨p,good⟩ := ((run_exact accepted).mp rfl).2
    exact Phase.project_of_certificate ((Phase.board_exact ..).mp good) a
  next => contradiction

def tryPhase (f : Rows) : Option Bool :=
  if narrow f then (phaseRecover f).bind PinnedBalancedPadding.Phases.solve else none

private theorem try_phase_exact {f : Rows} {b : Bool} (hit : tryPhase f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  unfold tryPhase at hit
  split at hit
  next small =>
    cases got : phaseRecover f with
    | none => simp [got] at hit
    | some g =>
      have decided : PinnedBalancedPadding.Phases.solve g = some b :=
        by simpa only [got,Option.bind_some] using hit
      have width := (narrow_exact f).mp small
      have stripped : g = PinnedBalancedPadding.strip f := by
        unfold phaseRecover at got
        split at got
        · exact (Option.some.inj got).symm
        · contradiction
      have thin : ∀ r ∈ g,r.length ≤ 3 := by
        intro r hr
        rw [stripped] at hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        simpa only [Clause.relabel,List.length_map] using width s (List.mem_filter.mp hs).1
      have exactSat : g.Satisfiable ↔ f.Satisfiable := by
        constructor
        · rintro ⟨a,model⟩
          obtain ⟨a',_,good⟩ := (phase_recover_exact got a).mpr model
          exact ⟨a',good⟩
        · rintro ⟨a,model⟩
          exact ⟨a ∘ DenseLinearPadding.home,(phase_recover_exact got _).mp ⟨a,rfl,model⟩⟩
      refine (Phase.solve_exact decided).trans ?_
      change ((∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
      rwa [and_iff_right thin,and_iff_right width]
  next => contradiction

def tryLocal (f : Rows) : Option Bool :=
  (run f).orElse (fun _ => tryPhase f)

def solve (f : Rows) : Option Bool :=
  (SameScopeTrim.BinaryClosure.ClosedHorn.solve f).orElse (fun _ => tryLocal f)

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases early : SameScopeTrim.BinaryClosure.ClosedHorn.solve f with
  | none =>
    cases localResult : run f with
    | none => exact try_phase_exact (by simpa only [solve,tryLocal,early,localResult,Option.orElse_none] using hit)
    | some c => exact run_exact (localResult.trans (by
        simpa only [solve,tryLocal,early,localResult,Option.orElse_none,Option.orElse_some] using hit))
  | some c =>
    exact Prepared.solve_exact (early.trans (by simpa only [solve,early,Option.orElse_some] using hit))

theorem solve_retains {f : Rows} {b : Bool} (old : SameScopeTrim.BinaryClosure.ClosedHorn.solve f = some b) :
    solve f = some b := by simp only [solve,old,Option.orElse_some]

#print axioms discover_complete
#print axioms decide_split_exact
#print axioms run_exact
#print axioms phase_recover_exact
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.ConditionalHornPairs
