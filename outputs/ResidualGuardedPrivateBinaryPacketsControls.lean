import ResidualGuardedPrivateBinaryPackets

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateBinaryPackets.Controls

open Cslib.Logic.PL
open PhaseJoin Cofactor
open GuardComponents (Block)
open PrivatePivotBinaryInterface (raw blocks)
open BinaryComponentInterface (majority binary_cnf_majority)
open AffineConditionedPackets (Source)
open ParallelBinaryPivotPackets (SplitRow)
open BinaryExactClosurePackets (entails entails_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundary_exact)

set_option maxHeartbeats 650000
set_option maxRecDepth 24500
attribute [local irreducible] BinaryExactClosurePackets.certify BinaryExactClosurePackets.entails
  ParallelBinaryPivotPackets.summary

def packet : CNF Nat :=
  [[(0,true),(10,true)],[(1,true),(12,false)],[(0,false),(1,false),(13,true)],
   [(10,false),(11,true)],[(11,false),(12,true)],[(12,true),(14,true)],[(13,true),(14,true)]]

def cut : List Nat := [0,1]
def block : Block := (blocks (packet,cut)).headD []
def source : Source := (AffineCoordinatePackets.board (raw block),raw block)

def gate : Clause Nat := [(0,true),(1,true)]

theorem one_block : blocks (packet,cut) = [block] := by decide +kernel

def leftOnly : Assignment := fun v => v == 0 || v == 14
def rightOnly : Assignment := fun v => v == 1 || v == 10 || v == 11 || v == 12 || v == 14
def both : Assignment := fun v => v == 0 || v == 1 || v == 13 || v == 14

theorem fresh_gate : (compile [] block).map (fun g => g.contains gate) = some true := by
  decide +kernel

theorem raw_compiler_declines : BinaryExactClosurePackets.certify source = none := by
  cases h : BinaryExactClosurePackets.certify source with
  | none => rfl
  | some g =>
    have exact_ := BinaryExactClosurePackets.certify_exact h
      (fun _ => AffineCoordinatePackets.board_sound (f := raw block))
    have a : source.2.eval leftOnly = true := by decide +kernel
    have b : source.2.eval rightOnly = true := by decide +kernel
    have c : source.2.eval both = true := by decide +kernel
    have model := binary_cnf_majority (BinaryExactClosurePackets.certify_width h)
      ((exact_ _).mpr a) ((exact_ _).mpr b) ((exact_ _).mpr c)
    have zero : source.2.eval (majority leftOnly rightOnly both) = false := by decide +kernel
    exact False.elim (Bool.noConfusion (zero.symm.trans ((exact_ _).mp model)))

theorem unit_tails_decline : ParallelBinaryPivotPackets.certify block = none := by
  let row : SplitRow := ([],[(10,false),(11,true)])
  let bank := ParallelBinaryPivotPackets.summary block
  have existsModel : bank.eval leftOnly = true := by
    change (ParallelBinaryPivotPackets.summary block).eval leftOnly = true
    unfold ParallelBinaryPivotPackets.summary
    apply (boundary_exact (BinaryPivotClosurePackets.collect_width _) _ _).mpr
    exact ⟨leftOnly,BinaryPivotClosurePackets.collect_sound (f := raw block) (by decide +kernel),
      fun _ _ => rfl⟩
  have noGuard : !entails bank [] = true := by
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro on
    have absurd := (entails_exact (ParallelBinaryPivotPackets.summary_width block) []).mp on leftOnly existsModel
    simp [Clause.eval_nil] at absurd
  have present : row ∈ block := by decide +kernel
  have kept : row ∈ ParallelBinaryPivotPackets.live bank block :=
    List.mem_filter.mpr ⟨present,noGuard⟩
  have noUnits : ParallelBinaryPivotPackets.unitOnly (ParallelBinaryPivotPackets.live bank block) ≠ true := by
    intro units
    have wrong := List.all_eq_true.mp units row kept
    simp [row] at wrong
  unfold ParallelBinaryPivotPackets.certify
  change (if ParallelBinaryPivotPackets.verifies bank block then some bank else none) = none
  have refused : ParallelBinaryPivotPackets.verifies bank block = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    exact noUnits ((Bool.and_eq_true_iff.mp yes).1)
  simp [refused]

theorem private_contradiction :
    compile [] [([],[(3,true)]),([],[(3,false)])] = some [[]] := by
  decide +kernel

theorem packet_decides : solveWith 0 packet = some true := by
  obtain ⟨g,hit,_⟩ := Option.map_eq_some_iff.mp fresh_gate
  have holds := certify_unconditional hit
  have prepared : prepare (packet,cut) = some ([],g.dedup) := by
    simp [prepare,one_block,report,holds,AffinePairPackets.merge]
  have finish := AffinePairPackets.finish_small_presentation (prepare_exact prepared).1
    (H := []) (by simp) (fun _ => Iff.rfl)
  have complete : (decideCut (packet,cut)).isSome = true := by
    simpa [decideCut,prepared] using finish
  obtain ⟨ans,result⟩ := Option.isSome_iff_exists.mp complete
  have used : cut ∈ CoveredPairClosure.candidates packet := by decide +kernel
  cases h : locate packet with
  | none =>
    have missing : decideCut (packet,cut) = none := (List.findSome?_eq_none_iff.mp h) cut used
    exact (Option.some_ne_none ans (result.symm.trans missing)).elim
  | some b =>
    have found : solveWith 0 packet = some b := by simp [solveWith,h]
    have sat : packet.Satisfiable := ⟨leftOnly,by decide +kernel⟩
    exact found.trans (congrArg some ((solve_with_exact found).mpr sat))

end CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateBinaryPackets.Controls
