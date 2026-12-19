import ResidualProbeSharedSeedPairCoverSignedInteractionPinsCover

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins

open TwoPortPrices (atMask Prices)
open Cslib.Logic.PL

private def ring (x y z : Nat) : List Term :=
  [((x,y),(0,0,0,1)),((y,z),(0,0,0,1)),((x,z),(0,0,0,1))]

private def field (v : Nat) : Term := ((v,v),(1,0,0,0))

private def joined : List Term := ring 0 1 2 ++ ring 0 3 4 ++ [0,1,2,3,4].map field

private def separate : List Term := ring 0 1 2 ++ ring 3 4 5 ++ [0,1,2,3,4,5].map field

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

theorem shared_vertex_found :
    locate 0 (merge joined) = none ∧ ((locate 1 (merge joined)).map Prod.fst) = some [0] := by
  decide +kernel

theorem distinct_cycles_need_two :
    locate 1 (merge separate) = none ∧ (locate 2 (merge separate)).isSome = true := by
  constructor
  · decide +kernel
  · by_cases none : locate 2 (merge separate) = none
    · have admissible : [0,3] ∈ candidates 2 (merge separate) := by decide +kernel
      have valid : Compatible (freeRows (merge separate) [0,3]) (fun v => v == 1 || v == 4) := by
        apply (frame_formula_exact _ _).mp
        decide +kernel
      exact False.elim ((locate_missing ..).mp none ⟨[0,3],admissible,_,valid⟩)
    · cases h : locate 2 (merge separate)
      · exact (none h).elim
      · rfl

private theorem found_answer (cap k : Nat) (rows : List Term)
    (present : (locate cap (merge rows)).isSome = true) : ∃ b, solve cap (rows,k) = some b := by
  cases h : locate cap (merge rows) with
  | none => simp [h] at present
  | some p =>
    exact ⟨scanMasks cap ((merge rows).map (conditioned p.2.contains),k) p.1,by simp [solve,h]⟩

theorem joined_three_threshold :
    solve 1 (joined,2) = some false ∧ solve 1 (joined,3) = some true := by
  have present : (locate 1 (merge joined)).isSome = true := by
    cases h : locate 1 (merge joined) with
    | none =>
      have bad := shared_vertex_found.2
      rw [h] at bad
      contradiction
    | some p => rfl
  obtain ⟨b,no⟩ := found_answer 1 2 joined present
  obtain ⟨c,yes⟩ := found_answer 1 3 joined present
  have small : ¬ within joined 2 := by
    rintro ⟨a,cheap⟩
    have lower : 3 ≤ score joined a := by
      cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;> cases u : a 3 <;> cases v : a 4 <;>
        simp [score,joined,ring,field,atMask,Prices.empty,Prices.left,Prices.right,Prices.both,x,y,z,u,v]
    omega
  have feasible : within joined 3 := ⟨fun v => v == 2 || v == 4,by decide +kernel⟩
  have n : b = false := Bool.eq_false_iff.mpr fun wrong => small ((solve_exact no).mp wrong)
  have y : c = true := (solve_exact yes).mpr feasible
  exact ⟨no.trans (congrArg some n),yes.trans (congrArg some y)⟩

theorem separated_four_answer :
    solve 1 (separate,4) = none ∧ solve 2 (separate,4) = some true := by
  have first : solve 1 (separate,4) = none := by simp [solve,distinct_cycles_need_two.1]
  obtain ⟨b,answer⟩ := found_answer 2 4 separate distinct_cycles_need_two.2
  have yes : within separate 4 := ⟨fun v => v == 2 || v == 5,by decide +kernel⟩
  exact ⟨first,answer.trans (congrArg some ((solve_exact answer).mpr yes))⟩

private theorem cnf_has_answer (f : CNF Nat) (yes : (fromSAT 0 f).isSome = true) : ∃ b, fromSAT 0 f = some b := by
  cases h : fromSAT 0 f with
  | none => simp [h] at yes
  | some b => exact ⟨b,rfl⟩

theorem binary_cnf_controls :
    fromSAT 0 [[(2^20,true)]] = some true ∧ fromSAT 0 [[(2^20,true)],[(2^20,false)]] = some false := by
  obtain ⟨b,first⟩ := cnf_has_answer [[(2^20,true)]] (by decide +kernel)
  obtain ⟨c,second⟩ := cnf_has_answer [[(2^20,true)],[(2^20,false)]] (by decide +kernel)
  have yes : b = true := (from_sat_exact first).mpr
    ⟨fun _ => true,by simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]⟩
  have no : c = false := Bool.eq_false_iff.mpr fun possible => by
    obtain ⟨a,holds⟩ := (from_sat_exact second).mp possible
    simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] at holds
  exact ⟨first.trans (congrArg some yes),second.trans (congrArg some no)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Pins
