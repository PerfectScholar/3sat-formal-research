import ResidualAffineCoverGuardResynthesizeScan

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Linear (Nonzero query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Quartet (cross)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialRank (sums_count)

set_option maxRecDepth 12200
set_option maxHeartbeats 3000000

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (size : Nat)
    (fixed : ∀ x,(f x).length = size) :
    (xs.flatMap f).length = xs.length * size := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.flatMap_cons,List.length_append,fixed,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem accepted_pair_trial_count {p : ParentPair} (width : (mentions p).length = 5) :
    (trials p).length = 262144 := by
  let rows := inventory p
  have slots : rows.length = 64 := by
    simp [rows,inventory,sums_count,pinList,width]
  have pairs : (cross rows).length = 64 * 64 := by
    unfold cross
    rw [flat_length rows _ 64 (fun _ => by simp [slots]),slots]
  change ((cross rows).flatMap (fun p => rows.map fun r => [p.1,p.2,r])).length = 262144
  rw [flat_length (cross rows) _ 64 (fun _ => by simp [slots]),pairs]

namespace Controls

/-- Only the first row is ready initially. The other live rank-one
rows appear after the first rejection and then after subsequent rejections. -/
def serial (switch : Bool) : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(3,false),(4,true),(5,true)],
    [(5,false),(1,true),(6,true)],[(6,false),(2,true),(7,true)],
    [(7,false),(4,true),(8,true)],[(3,switch),(6,false),(8,false)]]

def serialGuard : Equations := [⟨[0,1],false⟩,⟨[0,2],false⟩,⟨[0,4],false⟩]

def firstTwo : ParentPair :=
  ([(1,true),(2,true),(3,true)],[(3,false),(4,true),(5,true)])

theorem serial_shape :
    HornPair.LinearThree (serial false) ∧ Nonzero (serial false) := by
  unfold HornPair.LinearThree Nonzero
  decide +kernel

theorem second_row_needs_the_first :
    let after := AffineCoverClosure.advance (serialGuard,(query (serial false)).2)
    ((query (serial false)).2.map (rank serialGuard)) = [1,2,2,2,2,3] ∧
      after.2.map (rank after.1) = [1,2,2,2,2] ∧
      impossible (query (serial false)) serialGuard = true ∧
      impossible (query (serial true)) serialGuard = false := by
  decide +kernel

theorem serial_guard_is_a_fresh_candidate :
    (mentions firstTwo).length = 5 ∧
      serialGuard ∈ trials firstTwo ∧ certify (query (serial false)) serialGuard = true := by
  refine ⟨by decide +kernel, mem_trials (by rfl) ?_,by decide +kernel⟩
  intro r hr
  simp only [serialGuard,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> decide +kernel

theorem discovers_a_fresh_serial_guard : ∃ g,find (serial false) = some g :=
  find_complete serial_shape.1 serial_shape.2
    ((certify_exact ..).mp serial_guard_is_a_fresh_candidate.2.2)

end Controls
end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
