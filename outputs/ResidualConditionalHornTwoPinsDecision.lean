import ResidualConditionalHornTwoPinsCompact

namespace CanonicalResidual.ConditionalHornPairs
namespace TwoPins

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (clause)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 3600000

def finish (f board : Rows) : Bool :=
  HornSAT.solve (PolarityChange.formula (TwoSAT.assignment board) f)

private theorem finish_exact {f board : Rows}
    (eval : ∀ mask : Nat → Bool,board.eval mask = (Orientation.checks f).eval mask)
    (yes : TwoSAT.solve board = true) : finish f board = true ↔ f.Satisfiable := by
  obtain ⟨thin,sat⟩ := (TwoSAT.solve_eq_true_iff board).mp yes
  have mask := eval _ ▸ TwoSAT.eval_assignment_of_satisfiable thin sat
  have horn := (Orientation.checks_exact ..).mp mask
  rw [finish,HornSAT.solve_eq_true_iff,and_iff_right horn]
  exact PolarityChange.formula_sat ..

private theorem renamable_iff {f board : Rows}
    (eval : ∀ mask : Nat → Bool,board.eval mask = (Orientation.checks f).eval mask) :
    board.Satisfiable ↔ Orientation.Renamable f :=
  exists_congr fun m => (congrArg (· = true) (eval m)).to_iff.trans (Orientation.checks_exact m f)

def descend (f : Rows) (data : List Occurrence) : Option Bool :=
  let board := unpinned data
  if TwoSAT.solve board then some (finish f board)
  else (discover data).map (evaluate f)

def child (f : Rows) (rs : List Occurrence) (u : Nat) (a : Bool) : Option Bool :=
  descend (f.restrict u a) (childData rs u a)

private theorem descend_exact {f : Rows} {data : List Occurrence} {b : Bool}
    (here : ∀ m, (unpinned data).eval m = (Orientation.checks f).eval m)
    (below : ∀ v c m,(branch data v c).eval m = (Orientation.checks (f.restrict v c)).eval m)
    (hit : descend f data = some b) : b = true ↔ f.Satisfiable := by
  simp only [descend] at hit
  split at hit
  next yes => exact (Option.some.inj hit) ▸ finish_exact here yes
  next _ =>
    cases found : discover data with
    | none => simp [found] at hit
    | some d =>
      have answer : evaluate f d = b := Option.some.inj (by simpa only [found,Option.map_some] using hit)
      obtain ⟨lo,hi,passLo,passHi⟩ := discover_sound found
      rw [← answer,evaluate,Bool.or_eq_true,lo,hi]
      rw [lo] at passLo
      rw [hi] at passHi
      exact (or_congr (finish_exact (below d.1 false) passLo)
        (finish_exact (below d.1 true) passHi)).trans (CNF.satisfiable_iff_restrict f d.1).symm

theorem child_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) {u : Nat} {a b : Bool}
    (hit : child f (compact (recorded f)) u a = some b) :
    b = true ↔ (f.restrict u a).Satisfiable :=
  descend_exact (child_unpinned_exact width u a) (twice_exact width u a) hit

def ChildFits (f : Rows) : Prop :=
  Orientation.Renamable f ∨ ∃ v,Orientation.Renamable (f.restrict v false) ∧
    Orientation.Renamable (f.restrict v true)

theorem child_detects {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) (u : Nat) (a : Bool)
    (fit : ChildFits (f.restrict u a)) :
    (child f (compact (recorded f)) u a).isSome = true := by
  let data := childData (compact (recorded f)) u a
  change (descend (f.restrict u a) data).isSome = true
  simp only [descend]
  split
  · rfl
  next no =>
    have thin : ∀ r ∈ unpinned data,r.length ≤ 2 := by
      intro r used
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
      exact le_rfl
    have bad : ¬ (unpinned data).Satisfiable := fun yes =>
      no ((TwoSAT.solve_eq_true_iff _).mpr ⟨thin,yes⟩)
    rcases fit with direct | ⟨v,lo,hi⟩
    · exact (bad ((renamable_iff (child_unpinned_exact width u a)).mpr direct)).elim
    · have found := discover_complete bad ⟨v,
        (renamable_iff (twice_exact width u a v false)).mpr lo,
        (renamable_iff (twice_exact width u a v true)).mpr hi⟩
      simpa using found

def combine (lo hi : Option Bool) : Option Bool :=
  match lo,hi with
  | some a,some b => some (a || b)
  | _,_ => none

def attempt (f : Rows) (data : List Occurrence) (u : Nat) : Option Bool :=
  combine (child f data u false) (child f data u true)

def search (f : Rows) : Option Bool :=
  let data := compact (recorded f)
  f.distinctVars.findSome? (attempt f data)

theorem search_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) {b : Bool}
    (hit : search f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨_,u,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  cases lo : child f (compact (recorded f)) u false with
  | none => simp [attempt,lo,combine] at found
  | some a =>
    cases hi : child f (compact (recorded f)) u true with
    | none => simp [attempt,lo,hi,combine] at found
    | some c =>
      have answer : (a || c) = b := Option.some.inj (by simpa only [attempt,lo,hi,combine] using found)
      rw [← answer,Bool.or_eq_true]
      exact (or_congr (child_exact width lo) (child_exact width hi)).trans
        (CNF.satisfiable_iff_restrict f u).symm

theorem search_detects {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3)
    (fit : ∃ u ∈ f.distinctVars,ChildFits (f.restrict u false) ∧ ChildFits (f.restrict u true)) :
    (search f).isSome = true := by
  obtain ⟨u,present,lo,hi⟩ := fit
  cases hit : search f with
  | some b => rfl
  | none =>
    have failed := List.findSome?_eq_none_iff.mp hit u present
    have bothLo := child_detects width u false lo
    have bothHi := child_detects width u true hi
    cases l : child f (compact (recorded f)) u false <;>
      cases r : child f (compact (recorded f)) u true <;>
      simp_all [attempt,combine]

def run (f : Rows) : Option Bool :=
  if narrow f then search (Prepared.ready f) else none

theorem run_exact {f : Rows} {b : Bool} (hit : run f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold run at hit
  split at hit
  next valid =>
    have width := (narrow_exact f).mp valid
    change b = true ↔ (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable
    rw [and_iff_right width]
    exact (search_exact (ready_width width) hit).trans (exists_congr (Prepared.ready_eval width))
  next => contradiction

def solve (f : Rows) : Option Bool :=
  (ConditionalHornPairs.solve f).orElse (fun _ => run f)

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases old : ConditionalHornPairs.solve f with
  | none => exact run_exact (by simpa only [solve,old,Option.orElse_none] using hit)
  | some c =>
    exact ConditionalHornPairs.solve_exact (old.trans (by simpa only [solve,old,Option.orElse_some] using hit))

theorem solve_retains {f : Rows} {b : Bool} (hit : ConditionalHornPairs.solve f = some b) :
    solve f = some b := by simp [solve,hit]

#print axioms child_exact
#print axioms child_detects
#print axioms search_exact
#print axioms search_detects
#print axioms run_exact
#print axioms solve_exact
#print axioms solve_retains

end TwoPins
end CanonicalResidual.ConditionalHornPairs
