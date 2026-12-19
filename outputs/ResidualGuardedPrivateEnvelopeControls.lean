import ResidualGuardedPrivateEnvelope

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (splitRows)

set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

def branched : CNF Nat :=
  [[(10,true)],[(13,false)],
   [(0,true),(10,false),(11,true)],[(0,true),(11,false),(13,true)],
   [(0,true),(10,false),(12,true)],[(0,true),(12,false),(13,true)]]

def forbidden : CNF Nat := branched ++ [[(0,false)]]

theorem serial_check_declines : GuardedLayerCut.QuotientRecovery.decideCut (branched,[0]) = none := by
  decide +kernel

theorem unconditional_upper_fails :
    TwoSAT.solve (mayRows (GuardImplicationTable.build []) (splitRows (branched,[0]))) = false := by
  decide +kernel

theorem positive_probe_succeeds :
    certifies (splitRows (branched,[0])) [] [(0,false)] = true := by decide +kernel

theorem branched_cut_decides : decideCut (branched,[0]) = some true := by decide +kernel

theorem forbidden_cut_decides : decideCut (forbidden,[0]) = some false := by decide +kernel

def cascade : CNF Nat :=
  [[(0,true),(10,true)],[(1,true),(10,false)],[(0,true),(11,true)],
    [(2,true),(11,false),(12,true)],[(1,false),(12,false)]]

def cascadeCut : GuardComponents.Query := (cascade,[0,1,2])
def first : Clause Nat := [(0,true),(1,true)]
def next : Clause Nat := [(0,true),(2,true)]
def blocked : Assignment := fun v => v == 1

theorem first_conflict : first ∈ rounds cascadeCut 1 := by decide +kernel

theorem first_round_still_permits :
    (rounds cascadeCut 1).eval blocked = true ∧ next.eval blocked = false := by decide +kernel

theorem learns_through_first_round : next ∈ rounds cascadeCut 2 := by
  have used : next ∈ pool cascadeCut := by decide +kernel
  have learned : refuted (splitRows cascadeCut) (rounds cascadeCut 1) next = true := by decide +kernel
  change next ∈ step (work cascadeCut) (rounds cascadeCut 1)
  exact List.mem_filter.mpr ⟨used,Bool.or_eq_true_iff.mpr (.inr learned)⟩

private theorem entry_of_cut {f : CNF Nat} {s : TwoNameComponentQuotient.Names} {b : Bool}
    (used : s ∈ CoveredPairClosure.candidates f) (ran : decideCut (f,s) = some b) :
    solveWith 0 f = some b := by
  cases h : locate f with
  | none =>
    have miss : decideCut (f,s) = none := (List.findSome?_eq_none_iff.mp h) s used
    exact (Option.some_ne_none b (ran.symm.trans miss)).elim
  | some a =>
    obtain ⟨_,_,_,_,got,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact got).trans (cut_exact ran).symm)
    simp [solveWith,h,same]

theorem branched_sat : solveWith 0 branched = some true :=
  entry_of_cut (by decide +kernel) branched_cut_decides

theorem forbidden_unsat : solveWith 0 forbidden = some false :=
  entry_of_cut (by decide +kernel) forbidden_cut_decides

end CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope.Controls
