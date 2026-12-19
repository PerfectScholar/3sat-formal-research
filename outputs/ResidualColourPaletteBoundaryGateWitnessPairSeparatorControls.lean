import ResidualColourPaletteBoundaryGateWitnessPairSeparator

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairSeparator

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open Support (Scope Table)

set_option maxRecDepth 6500
set_option maxHeartbeats 1850000

private def ordinary (p l : Literal Nat) : Bool := !(p.1 == l.1) || (p.2 == l.2)

private def visibleTable (f : CNF Nat) : Table :=
  let names := GuardImplicationTable.vertices f
  GuardImplicationTable.recordRows names fun p => names.filter (ordinary p)

private theorem ordinary_exact {f : CNF Nat} (empty : Cones.board f = []) (p l : Literal Nat) :
    Support.compatible (GuardImplicationTable.build (Cones.board f),(p,l)) = ordinary p l := by
  apply Bool.eq_iff_iff.mpr
  rw [Support.compatible_exact,empty]
  simp only [ordinary,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,Bool.eq_false_iff]
  constructor
  · rintro ⟨a,_,held⟩
    by_cases eq : p.1 = l.1
    · have left : a p.1 = p.2 := held _ List.mem_cons_self
      have right : a l.1 = l.2 := held _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact Or.inr (left.symm.trans (eq.symm ▸ right))
    · exact Or.inl (fun h => eq (beq_iff_eq.mp h))
  · intro consistent
    let a (x : Nat) := if x = p.1 then p.2 else l.2
    have left : a p.1 = p.2 := by simp [a]
    have right : a l.1 = l.2 := by
      by_cases eq : l.1 = p.1
      · simp [a,eq,consistent.resolve_left (fun h => h (beq_iff_eq.mpr eq.symm))]
      · simp [a,eq]
    refine ⟨a,rfl,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> assumption

private theorem visible_exact (f : CNF Nat) (empty : Cones.board f = []) :
    (Support.setup f).1.1 = visibleTable f := by
  simp only [Support.setup,Support.cache,visibleTable,GuardImplicationTable.recordRows,ordinary_exact empty]

private def leftRoot : Clause Nat := [(0,true),(3,true),(6,true)]
private def rightRoot (s : Bool) : Clause Nat := [(1,s),(4,false),(7,false)]

private def twoRows (n : Nat) : CNF Nat :=
  [[(n,true),(n+1,true),(n+2,true)],[(n,false),(n+1,false),(n+2,false)]]

private def leavesRows : CNF Nat := twoRows 0 ++ twoRows 3 ++ twoRows 6
private def theta (s : Bool) : CNF Nat := leftRoot :: rightRoot s :: leavesRows
private def scope (s : Bool) : Scope := (visibleTable (theta s),theta s)

private theorem scope_exact (s : Bool) :
    ((Support.setup (theta s)).1.1,WitnessSplit.trim (Support.setup (theta s)).1) = scope s := by
  have board : Cones.board (theta s) = [] := by cases s <;> decide +kernel
  have trimmed : WitnessSplit.trim (Support.setup (theta s)).1 = theta s := by cases s <;> decide +kernel
  rw [visible_exact _ board,trimmed]
  rfl

theorem matched_cuts :
    ((scope false).2.all fun c => (WitnessSeparator.sides (scope false,c)).length == 1) = true ∧
    2 ≤ (WitnessSeparator.sides (scope true,[(0,false),(1,false),(2,false)])).length := by
  decide +kernel

theorem single_declines : WitnessSeparator.sweep (scope false) = none := by
  unfold WitnessSeparator.sweep
  apply List.findSome?_eq_none_iff.mpr
  intro c hc
  have count := beq_iff_eq.mp (List.all_eq_true.mp matched_cuts.1 c hc)
  simp [WitnessSeparator.test,count]

private def target : Cut := (scope false,(leftRoot,rightRoot false))

theorem double_cut_control :
    (sides target).length = 3 ∧ (sides target).all (fun c => c.length == 2) = true ∧
    (admissible (target.1.1,target.2)).length = 9 := by
  decide +kernel

theorem key_count_control :
    ((sides target).map (fun g => (keys ((target.1.1,target.2),g)).length)).sum = 12 := by
  decide +kernel

private theorem target_reply : test target = some true := by decide +kernel

theorem theta_decided :
    WitnessSeparator.attempt (WitnessSplit.prepare (theta false)) = none ∧
      runBank [theta false] = some true := by
  have live : (WitnessSplit.prepare (theta false)).1 = false := by decide +kernel
  have arm : second (scope false,leftRoot) = some true := by
    unfold second
    have rest : WitnessSeparator.remaining (scope false,leftRoot) = rightRoot false :: leavesRows := by
      decide +kernel
    rw [rest]
    change ((rightRoot false :: leavesRows).findSome? fun d => test (scope false,(leftRoot,d))) = some true
    rw [List.findSome?_cons]
    change (match test target with
      | none => leavesRows.findSome? (fun d => test (scope false,(leftRoot,d)))
      | some a => some a) = some true
    rw [target_reply]
  have selected : sweep (scope false) = some true := by
    unfold sweep
    change ((leftRoot :: rightRoot false :: leavesRows).findSome? fun c => second (scope false,c)) = some true
    rw [List.findSome?_cons,arm]
  have ready : attempt (WitnessSplit.prepare (theta false)) = some true := by
    unfold attempt
    rw [live]
    change sweep ((Support.setup (theta false)).1.1,WitnessSplit.trim (Support.setup (theta false)).1) = some true
    rw [scope_exact false]
    exact selected
  have declined : WitnessSeparator.attempt (WitnessSplit.prepare (theta false)) = none := by
    unfold WitnessSeparator.attempt
    rw [live]
    change WitnessSeparator.sweep ((Support.setup (theta false)).1.1,WitnessSplit.trim (Support.setup (theta false)).1) = none
    rw [scope_exact false]
    exact single_declines
  refine ⟨declined,?_⟩
  change (attempt (WitnessSplit.prepare (theta false))).orElse (fun _ => WitnessSeparator.runBank [theta false]) = some true
  simp only [ready,Option.orElse_some]

private def trial (s : Bool) : Side :=
  let c : Clause Nat := [(0,true),(2,true)]
  let d : Clause Nat := [(1,false),(3,true)]
  let g : CNF Nat := [[(0,false),(1,s),(4,true)]]
  ((visibleTable (c :: d :: g),(c,d)),g)

theorem matched_keys :
    (keys (trial true)).length = 4 ∧ (keys (trial false)).length = 2 := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPairSeparator
