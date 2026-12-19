import ResidualWideRelativeContextElimination
import ResidualWideRelativeReportEliminationControls

namespace CanonicalResidual.WideRelativeCompletion.ContextElimination.Controls

open Cslib.Logic.PL
open Entry.Exterior (Batch Ready Report)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PinSummary.ExteriorScope.GuardImplicationTable (build)

def strengthen (batch : Batch) (c : Clause Nat) : Batch :=
  let base := batch.1 ++ [c]
  let oracle := build base
  (base,batch.2.map (ReportElimination.trim oracle))

theorem strengthen_ready {batch : Batch} {c : Clause Nat} (ready : Ready batch) (size : c.length ≤ 2) :
    Ready (strengthen batch c) := by
  let base := batch.1 ++ [c]
  have thin : ProjectedPins.Binary base := by
    intro row used
    rcases List.mem_append.mp used with old | new_
    · exact ready.1 row old
    · obtain rfl := List.mem_singleton.mp new_
      exact size
  refine ⟨thin,?_⟩
  intro r used
  obtain ⟨old,seen,rfl⟩ := List.mem_map.mp used
  apply ReportElimination.rebase_ready ready.1 thin (ready.2 old seen).1
  intro a model
  exact ⟨a,(Bool.and_eq_true_iff.mp (by simpa only [base,CNF.eval_append] using model)).1,rfl⟩

def implied : Batch := strengthen ReportElimination.Controls.amended [(4,false),(3,true)]

def excluded : Batch := strengthen ReportElimination.Controls.amended [(4,false),(3,false)]

private def first (q : Batch) : Report := q.2.headD ([],[],[])

theorem implied_ready : Ready implied := strengthen_ready ReportElimination.Controls.amended_ready (by decide)

theorem excluded_ready : Ready excluded := strengthen_ready ReportElimination.Controls.amended_ready (by decide)

private theorem strengthen_scopes (batch : Batch) (c : Clause Nat) :
    (strengthen batch c).2.map Prod.fst = batch.2.map Prod.fst := by
  simp only [strengthen,List.map_map]
  rfl

theorem same_wiring :
    implied.1.map (List.map Prod.fst) = excluded.1.map (List.map Prod.fst) ∧
      implied.2.map Prod.fst = excluded.2.map Prod.fst := by
  constructor
  · change (ReportElimination.Controls.amended.1 ++ [[(4,false),(3,true)]]).map (List.map Prod.fst) =
      (ReportElimination.Controls.amended.1 ++ [[(4,false),(3,false)]]).map (List.map Prod.fst)
    simp only [List.map_append,List.map_cons,List.map_nil]
  · exact (strengthen_scopes _ _).trans (strengthen_scopes _ _).symm

/-- info: (true, true, true, true) -/
#guard_msgs in
#eval ((ReportElimination.eliminate implied (first implied)).isNone,
  (eliminate implied (first implied)).isSome,
  (eliminate excluded (first excluded)).isNone,
  (RelativePositiveBoundary.normalize (ReportElimination.outside (first excluded).1 excluded.1)
    (ReportElimination.packets
      ((ReportElimination.extract (first excluded).1 excluded.1).getD []) (first excluded))).isSome)

/-- info: some true -/
#guard_msgs in
#eval tryReport 2 implied (first implied)

def singletons : PositiveBoundary.Packets := [[3],[4],[5]]

def disjunctive : CNF Nat := [[(3,true),(4,true)]]

theorem disjunctive_covers {a : Nat → Bool} (ok : disjunctive.eval a = true) :
    PositiveBoundary.Holds singletons a := by
  have has : a 3 = true ∨ a 4 = true := by
    simpa [disjunctive,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] using ok
  rcases has with left | right
  · exact ⟨[3],by decide,by simp [left]⟩
  · exact ⟨[4],by decide,by simp [right]⟩

/-- info: (true, true) -/
#guard_msgs in
#eval ((RelativePositiveBoundary.normalize disjunctive singletons).isNone,
  (PositiveBoundary.compile singletons).isNone)

end CanonicalResidual.WideRelativeCompletion.ContextElimination.Controls
