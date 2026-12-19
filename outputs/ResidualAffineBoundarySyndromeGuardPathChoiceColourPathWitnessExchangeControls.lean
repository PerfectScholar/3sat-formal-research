import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeNative
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessControls

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encSystem)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

def chained : Query :=
  ([],[
    [literalCell (0,true),literalCell (1,true)],
    [literalCell (1,true),literalCell (2,true)],
    [literalCell (0,false)]])

def prior : Picks := [(1,0),(0,0)]

theorem previous_stalls :
    Witness.greedy chained [] 0 = some [(0,0)] ∧
    Witness.greedy chained [(0,0)] 1 = some prior ∧
    Witness.augment chained prior 2 = none ∧ Witness.certificate chained = false := by decide +kernel

theorem chain_found :
    follow (edges chained prior 2) 2 = (none,[(1,1),(0,1),(2,0)]) ∧
    build chained = some [(1,1),(0,1),(2,0)] ∧ certificate chained = true := by decide +kernel

theorem arbitrary_paths_may_fail :
    let x : Eqn := ⟨[0],true⟩
    let y : Eqn := ⟨[1],true⟩
    let w : Eqn := ⟨[2],true⟩
    let mixed : Eqn := ⟨[0,1],true⟩
    free [] [y] mixed = true ∧ free [] [x] mixed = true ∧
      free [] [x,y] w = true ∧ independent [] [w,mixed,mixed] = false := by decide +kernel

theorem dependent_scope : certificate redundant = false ∧ Satisfiable redundant :=
  ⟨by decide +kernel,necessary_scope.2⟩

def attemptRaw (f : CNF Nat) : Option Bool :=
  (Realization.Recovery.Unordered.candidates f).findSome? (fun bank => attempt ([],bank))

theorem attemptRaw_exact {f : CNF Nat} {b : Bool} (hit : attemptRaw f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨bs,listed,answer⟩ := List.exists_of_findSome?_eq_some hit
  have same := Realization.Recovery.Unordered.matches_sat
    (Realization.Recovery.Unordered.candidate_certified listed)
  exact (attempt_exact answer).trans ((Realization.raw_exact bs).symm.trans same.symm)

theorem attemptRaw_poly : ComputableInPolyTime attemptRaw encCNF (encOption encBool) := by
  let payload := (const (encOut := encSystem) []).prod (snd encCNF encBank)
  have solve : ComputableInPolyTime (fun p : CNF Nat × Bank => attempt ([],p.2))
      (encPair encCNF encBank) (encOption encBool) := attempt_poly.comp payload
  exact findSome_poly Realization.Recovery.Unordered.candidates_poly solve

theorem reordered_certificate {f : CNF Nat} {bs : Bank}
    (image : Realization.Recovery.Unordered.Reordered f (Realization.rawBank bs))
    (witness : certificate ([],bs) = true) : attemptRaw f = some true := by
  have inPool := Realization.Recovery.Unordered.reordered_candidate image
  have hit : attempt ([],bs) = some true := by simp [attempt,witness]
  cases got : attemptRaw f with
  | none =>
    have absent := List.findSome?_eq_none_iff.mp got bs inPool
    simp [absent] at hit
  | some b =>
    have eq := Realization.Recovery.Unordered.matches_sat
      (Realization.Recovery.Unordered.candidate_certified inPool)
    have sat := eq.mpr ((Realization.raw_exact bs).mpr (certificate_sound witness))
    exact congrArg some ((attemptRaw_exact got).mpr sat)

theorem mirrored_chain :
    attemptRaw (Realization.Recovery.Unordered.mirror (Realization.rawBank chained.2)) = some true :=
  reordered_certificate (Realization.Recovery.Unordered.mirror_reordered _) chain_found.2.2

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
