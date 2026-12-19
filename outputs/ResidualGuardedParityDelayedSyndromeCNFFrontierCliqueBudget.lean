import ResidualGuardedParityDelayedSyndromeCNFFrontierClique
import ResidualGuardedParityDelayedSyndromeCNFFrontierWidth

/-! A successful capped run must accommodate every reachable explicit table. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TernaryTable (Table)

theorem Reach.capped_tail {f left right : CNF Nat} {s out : Table} {cap : Nat}
    (reached : Reach f left right s) (ok : runCapped cap [] [[]] f = some out) :
    runCapped cap left s right = some out ∧ (left ≠ [] → (encTable s).length ≤ cap) := by
  induction reached with
  | init => exact ⟨ok,fun absent => (absent rfl).elim⟩
  | @next left row right states _ earlier =>
    have prefixOk := earlier.1
    cases accepted : limitAdvance cap (left,row,right,states) with
    | none => simp [runCapped,accepted] at prefixOk
    | some ts =>
      obtain ⟨same,within⟩ := limitAdvance_some accepted
      refine ⟨?_,fun _ => ?_⟩
      · simpa only [runCapped,accepted,Option.bind_some,same] using prefixOk
      · rwa [← same]

private theorem table_length_le_bits (states : Table) : states.length ≤ (encTable states).length := by
  induction states with
  | nil => decide
  | cons s rest ih =>
    simp only [encTable,length_encList,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

namespace Clique

theorem all_orders_required_budget {n cap : Nat} (large : 3 ≤ n) {f : CNF Nat}
    (order : f.Perm (formula n)) {out : Table} (ok : runCapped cap [] [[]] f = some out) :
    2^(n-2) ≤ cap := by
  obtain ⟨left,right,s,_,reached,width,lower⟩ := all_orders_lower (by omega) order
  have advanced : left ≠ [] := by
    intro eq
    simp [eq,GuardedCoreProjection.interface,CNF.vars] at width
    omega
  exact lower.trans ((table_length_le_bits s).trans ((reached.capped_tail ok).2 advanced))

theorem all_orders_small_budget {n cap : Nat} (large : 3 ≤ n) {f : CNF Nat}
    (order : f.Perm (formula n)) (insufficient : cap < 2^(n-2)) :
    decideCapped (cap,f) = none := by
  unfold decideCapped
  cases ok : runCapped cap [] [[]] f with
  | none => rfl
  | some out => exact False.elim ((Nat.not_le_of_gt insufficient) (all_orders_required_budget large order ok))

end Clique

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.Clique.all_orders_small_budget
