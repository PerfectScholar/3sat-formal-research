import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Closure

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxRecDepth 65000
set_option maxHeartbeats 18000000

private def word (a b c : Bool) : Pins := [(3,a),(4,b),(5,c)]

private def one : Report :=
  ([3,4,5],
    [word false false false,word false false true,word false true false,word false true true,
      word true false false,word true false true,word true true false,word true true true],
    [word false false true,word false true false,word true false false])

private def link (propagates : Bool) : CNF Nat := [[(0,!propagates),(1,true)]]

private def star : CNF Nat := [[(2,false),(3,true)],[(2,false),(4,false)],[(2,false),(5,false)]]

private def internal : CNF Nat :=
  [[(3,false),(4,false)],[(3,false),(5,false)],[(4,false),(5,false)]]

private def formula (useWire : Bool) : Mixed :=
  ([⟨[3,4,5],true⟩,⟨[1,2],true⟩,⟨[0],true⟩],internal ++ link useWire ++ star)

private def xorReport : Report :=
  ([1,2],[[(1,false),(2,false)],[(1,false),(2,true)],[(1,true),(2,false)],[(1,true),(2,true)]],
    [[(1,false),(2,true)],[(1,true),(2,false)]])

private def sample (useWire : Bool) : Batch :=
  (link useWire ++ star,
    [([0],[[(0,false)],[(0,true)]],[[(0,true)]]),xorReport,one])

private def trivial : Report := ([],[[]],[[]])

private def after : Batch := (star,[trivial,([2],[[(2,false)],[(2,true)]],[[(2,false)]]),one])

private def settled : Batch := ([],[trivial,trivial,one])

private theorem first_report : compact (sample true) = after := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem second_report : compact after = settled := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem final_empty : learn settled = [] := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem wire_report : collect 1 8 (formula true) = some (sample true) := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem reversed_report : collect 1 8 (formula false) = some (sample false) := by
  apply beq_iff_eq.mp
  decide +kernel

theorem second_pass_fixes_delayed_hub :
    2 ∈ names (compact (sample true)) ∧ 2 ∉ names (close (sample true)) := by
  have nonzero : (names (sample true)).length ≠ 0 := by decide +kernel
  have tail (n : Nat) : compact^[n] settled = settled := by
    have fixed : compact settled = settled := by
      simp [compact,final_empty,FloodClosure.collision]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]
  have stop : close (sample true) = compact (compact (sample true)) := by
    rw [close_projection,Function.iterate_succ_apply]
    cases h : (names (sample true)).length with
    | zero => exact (nonzero h).elim
    | succ n => rw [Function.iterate_succ_apply,first_report,second_report,tail]
  rw [stop,first_report,second_report]
  decide +kernel

private theorem original_declines : Tables.decide 1 2 (sample true) = none := by
  have nonbinary : binaryFinish (sample true) = none := by decide +kernel
  have off : CoverEliminate.Order.Interface.schedule 1 2
      (CoverEliminate.Scope.erase (prices (sample true))) = none := by decide +kernel
  simp [Tables.decide,nonbinary,CoverEliminate.Order.Interface.solve,off]

private theorem first_declines : Tables.decide 1 2 after = none := by
  have nonbinary : binaryFinish after = none := by decide +kernel
  have off : CoverEliminate.Order.Interface.schedule 1 2
      (CoverEliminate.Scope.erase (prices after)) = none := by decide +kernel
  simp [Tables.decide,nonbinary,CoverEliminate.Order.Interface.solve,off]

private theorem settled_succeeds : Tables.decide 1 2 settled = some true := by
  apply beq_iff_eq.mp
  decide +kernel

theorem wire_enables_second_pass :
    Consensus.attempt 1 8 1 2 (formula true) = none ∧
    attempt 1 8 1 2 (formula true) = some true := by
  have closeAfter := close_of_one_more (batch := after) (second_report.symm ▸ final_empty)
  have correct : close after = settled := closeAfter.trans second_report
  simp [Consensus.attempt,Consensus.decide,attempt,decide,afterFirst,wire_report,original_declines,
    first_report,first_declines,correct,settled_succeeds]

private theorem without_link : compact (sample false) = (star,[trivial,xorReport,one]) := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem unlinked_quiet : learn (compact (sample false)) = [] := by
  rw [without_link]
  apply beq_iff_eq.mp
  decide +kernel

private theorem unlinked_start_declines : Tables.decide 1 2 (sample false) = none := by
  have nonbinary : binaryFinish (sample false) = none := by decide +kernel
  have off : CoverEliminate.Order.Interface.schedule 1 2
      (CoverEliminate.Scope.erase (prices (sample false))) = none := by decide +kernel
  simp [Tables.decide,nonbinary,CoverEliminate.Order.Interface.solve,off]

private theorem unlinked_after_declines : Tables.decide 1 2 (compact (sample false)) = none := by
  rw [without_link]
  have nonbinary : binaryFinish (star,[trivial,xorReport,one]) = none := by decide +kernel
  have off : CoverEliminate.Order.Interface.schedule 1 2
      (CoverEliminate.Scope.erase (prices (star,[trivial,xorReport,one]))) = none := by decide +kernel
  simp [Tables.decide,nonbinary,CoverEliminate.Order.Interface.solve,off]

theorem reversed_wire_still_declines :
    attempt 1 8 1 2 (formula false) = none ∧ Satisfiable (formula false) := by
  have fixed : close (compact (sample false)) = compact (sample false) := by
    let b := compact (sample false)
    have quiet : learn b = [] := unlinked_quiet
    have h : compact b = b := by
      change (if FloodClosure.collision (learn b) then ([[]],[])
        else if (learn b).isEmpty then b else restrict b (learn b)) = b
      simp [quiet,FloodClosure.collision]
    have still : learn (compact b) = [] := h.symm ▸ quiet
    exact (close_of_one_more still).trans h
  refine ⟨?_,?_⟩
  · simp [attempt,decide,afterFirst,reversed_report,unlinked_start_declines,unlinked_after_declines,fixed]
  · let a (v : Nat) : Bool := v == 0 || v == 1 || v == 3
    refine ⟨a,?_,by decide +kernel⟩
    intro e he
    simp only [formula,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Closure

