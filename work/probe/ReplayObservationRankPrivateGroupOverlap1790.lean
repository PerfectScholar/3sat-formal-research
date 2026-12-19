import ResidualAffineObservationRankPrivateGroupOverlapNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap.Replay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Query Satisfiable deny)
open AffineRows (Equations)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PrivateGroupMass (directions bill)

set_option maxHeartbeats 2950000
set_option maxRecDepth 20000

private def table : List (List Nat) := [[0,1,4],[0,2,5],[1,2,6],[0,3,7],[1,3,8]]

private def fan : Query :=
  (table.map (fun ns => ⟨ns,true⟩),table.map fun ns => ns.map (·,false))

private def hub : Clause Nat := [(0,false),(1,false),(4,false)]

private theorem fan_sat : Satisfiable fan := by
  let a : Assignment := fun v => decide (4 ≤ v)
  have board : AffineRows.test fan.1 a = true := by decide +kernel
  have body : fan.2.eval a = true := by decide +kernel
  exact ⟨a,(AffineRows.test_exact ..).mp board,body⟩

theorem charges_exceed_one :
    bill 6 (directions fan.1 []) fan.2 = 80 ∧
    star 3 fan.1 [] fan.2 hub = 32 ∧
    PrivateGroupMass.eligible 3 fan fan.2 = false ∧
    eligible 3 fan fan.2.dedup = true := by
  decide +kernel

theorem one_pair_insufficient :
    ∀ c ∈ fan.2, ∀ d ∈ fan.2, credit 3 fan.1 [] c d ≤ 8 := by
  have numeric : fan.2.all (fun c => fan.2.all (fun d => decide (credit 3 fan.1 [] c d ≤ 8))) = true :=
    by decide +kernel
  exact fun c hc d hd => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp numeric c hc) d hd)

theorem all_denials_intersect :
    ∃ a : Assignment, fan.1.Holds a ∧ ∀ c ∈ fan.2, c.eval a = false := by
  let a : Assignment := fun _ => true
  have board : AffineRows.test fan.1 a = true := by decide +kernel
  have denied : fan.2.all (fun c => !(c.eval a)) = true := by decide +kernel
  exact ⟨a,(AffineRows.test_exact ..).mp board,fun c hc => by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp denied c hc⟩

private theorem private_fan_fixed : PrivateDirection.prepare fan = fan := by
  have eq : (PrivateDirection.prepare fan == fan) = true := by decide +kernel
  exact beq_iff_eq.mp eq

private theorem mass_fan_fixed : PrivateGroupMass.prepare 0 fan = fan := by
  unfold PrivateGroupMass.prepare
  rw [private_fan_fixed]
  have eq : (PrivateGroupMass.close 3 0 fan == fan) = true := by decide +kernel
  exact beq_iff_eq.mp eq

attribute [local irreducible] Absorbed.finish PrivateDirection.solve PrivateGroupMass.solve in
theorem fan_recovers :
    PrivateGroupMass.solve 0 0 0 fan = none ∧ solve 0 0 0 fan = some true := by
  obtain ⟨a,ha,denied⟩ := all_denials_intersect
  have fail : fan.2.eval a = false := by
    cases hit : fan.2.eval a with
    | false => rfl
    | true =>
      have used : hub ∈ fan.2 := List.mem_cons_self
      have yes := (CNF.eval_eq_true_iff ..).mp hit hub used
      exact (Bool.false_ne_true ((denied hub used).symm.trans yes)).elim
  have finished : Absorbed.finish 0 0 fan = none := by
    have stack : Stack.execute 0 0 fan = none := by
      rw [Stack.execute_eq]
      exact (zero_caps_terminal fan_sat ha fail).2.2
    have nonempty : fan.2.isEmpty = false := rfl
    simp [Absorbed.finish,nonempty,stack]
  have privateNone : PrivateDirection.solve 0 0 fan = none := by
    cases reply : PrivateDirection.solve 0 0 fan with
    | none => rfl
    | some b =>
      have yes := (PrivateDirection.solve_exact reply).mpr fan_sat
      subst b
      have cleared := (PrivateDirection.zero_caps_iff_cleared fan_sat).mp reply
      rw [private_fan_fixed] at cleared
      contradiction
  refine ⟨?_,?_⟩
  · unfold PrivateGroupMass.solve
    simp [mass_fan_fixed,finished,privateNone]
  · apply solve_of_cleared _ fan_sat
    unfold prepare
    rw [mass_fan_fixed]
    exact close_of_full_offer charges_exceed_one.2.2.2

private def guardBoard : Equations := [⟨[0,1,2,3],false⟩]
private def left : Clause Nat := [(0,true),(1,true)]
private def right : Clause Nat := [(0,true),(2,true)]

theorem compatible_pair_may_miss_exterior :
    fullProjection guardBoard (deny left) [3] = true ∧
    fullProjection guardBoard (deny right) [3] = true ∧
    XORSAT.solve (deny (left ++ right) ++ guardBoard) = true ∧
    fullProjection guardBoard (deny (left ++ right)) [3] = false ∧
    credit 3 guardBoard [3] left right = 0 := by
  decide +kernel

theorem omitting_exterior_gives_credit :
    fullProjection guardBoard (deny (left ++ right)) [] = true ∧
    credit 3 guardBoard [] left right = 8 := by
  decide +kernel

private def alternatingBoard : Equations := [⟨[1,2,3],false⟩]
private def alternatingBody : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(2,true)],[(0,false),(1,true)],[(0,false),(2,false)]]

/-- Each exterior value has a repair, but there is no common pair to credit.
    This separates the uniform-pair detector from the fibrewise equality law. -/
theorem alternating_pairs_escape :
    bill 3 (directions alternatingBoard [3]) alternatingBody = 8 ∧
    test 3 alternatingBoard [3] alternatingBody = false ∧
    ∀ a : Assignment, ∃ b : Assignment,
      alternatingBoard.Holds b ∧ alternatingBody.eval b = true ∧ b 3 = a 3 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro a
  cases reading : a 3
  · let b : Assignment := fun v => v == 1 || v == 2
    have board : AffineRows.test alternatingBoard b = true := by decide +kernel
    have body : alternatingBody.eval b = true := by decide +kernel
    exact ⟨b,(AffineRows.test_exact ..).mp board,body,rfl⟩
  · let b : Assignment := fun v => v == 0 || v == 1 || v == 3
    have board : AffineRows.test alternatingBoard b = true := by decide +kernel
    have body : alternatingBody.eval b = true := by decide +kernel
    exact ⟨b,(AffineRows.test_exact ..).mp board,body,rfl⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap.Replay

