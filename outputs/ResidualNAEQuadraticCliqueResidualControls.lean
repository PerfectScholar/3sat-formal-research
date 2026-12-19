import ResidualNAEQuadraticCliqueResidualHardness

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual.Controls

open Cslib.Logic.PL
open Iteration (Feasible)

private def yes : Query := (1,(0,[]))
private def no : Query := (1,(-1,[]))

theorem opposite_decided_fixed_points :
    closed yes ∧ closed no ∧ ¬ unresolved yes ∧ ¬ unresolved no ∧ Feasible yes.2 ∧ ¬ Feasible no.2 := by
  have yesFixed : closed yes := (closed_check_exact yes).mp (by decide)
  have noFixed : closed no := (closed_check_exact no).mp (by decide)
  have yesNotPending : ¬ unresolved yes := by
    intro h
    have hit := (unresolved_check_exact yes).mpr h
    rw [show unresolvedCheck yes = false by decide] at hit
    contradiction
  have noNotPending : ¬ unresolved no := by
    intro h
    have hit := (unresolved_check_exact no).mpr h
    rw [show unresolvedCheck no = false by decide] at hit
    contradiction
  have sat : Feasible yes.2 := ⟨fun _ => false,by norm_num [yes,energyCost]⟩
  have unsat : ¬ Feasible no.2 := by rintro ⟨a,h⟩; norm_num [no,energyCost] at h
  exact ⟨yesFixed,noFixed,yesNotPending,noNotPending,sat,unsat⟩

private def sat : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def unsat : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
    [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

#guard reduce yes == yes
#guard reduce no == no
#guard run (source sat) = some true
#guard run (source unsat) = some false
#guard source [[(0,true)]] == no
#guard finish (fun _ => false) (source sat) = true

#eval ((closedCheck yes,unresolvedCheck yes,run yes), (closedCheck no,unresolvedCheck no,run no),
  (run (source sat),run (source unsat)))

#print axioms opposite_decided_fixed_points

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Residual.Controls
