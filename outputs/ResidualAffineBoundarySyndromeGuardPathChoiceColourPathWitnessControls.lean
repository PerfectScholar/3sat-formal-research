import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

def coupled : Query :=
  ([],[
    [literalCell (0,true),literalCell (1,true),literalCell (2,true)],
    [literalCell (1,true),literalCell (2,true),literalCell (3,true)],
    [literalCell (2,true),literalCell (3,true),literalCell (0,true)],
    [literalCell (0,false),literalCell (1,false),literalCell (2,false)]])

def greedyPrefix : Picks := [(2,0),(1,0),(0,0)]

theorem prefix_greedy :
    greedy coupled [] 0 = some [(0,0)] ∧
    greedy coupled [(0,0)] 1 = some [(1,0),(0,0)] ∧
    greedy coupled [(1,0),(0,0)] 2 = some greedyPrefix := by decide +kernel

theorem greedy_stops : greedy coupled greedyPrefix 3 = none := by decide +kernel

theorem exchange_succeeds :
    augment coupled greedyPrefix 3 = some [(3,2),(2,1),(1,0),(0,0)] ∧
      certificate coupled = true := by decide +kernel

theorem prior_rank_one_fixed : RankOneClosure.step (compile coupled) = compile coupled := by decide +kernel

theorem none_private : coupled.2.zipIdx.all (fun p =>
    (offers p.1).all (fun e => !free coupled.1 ((coupled.2.eraseIdx p.2).flatMap offers) e)) = true := by
  decide +kernel

def redundant : Query := ([],[[literalCell (0,true)],[literalCell (0,true)]])

theorem necessary_scope : certificate redundant = false ∧ Satisfiable redundant := by
  refine ⟨by decide +kernel,?_⟩
  apply (fromCNF_exact [[(0,true)],[(0,true)]]).mpr
  exact ⟨fun _ => true,rfl⟩

theorem attempt_retains {q : Query} {b : Bool} (old : Symbolic.attempt q = some b) : attempt q = some b := by
  cases yes : certificate q
  · simpa [attempt,yes] using old
  · have result := (Symbolic.attempt_exact old).mpr (certificate_sound yes)
    simp [attempt,yes,result]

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

theorem reordered_witness {f : CNF Nat} {bs : Bank} (image : Realization.Recovery.Unordered.Reordered f (Realization.rawBank bs))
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

theorem mirrored_coupled :
    attemptRaw (Realization.Recovery.Unordered.mirror (Realization.rawBank coupled.2)) = some true :=
  reordered_witness (Realization.Recovery.Unordered.mirror_reordered _) exchange_succeeds.2

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness
