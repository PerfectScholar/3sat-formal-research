import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentReplay
import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent.Controls

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Endpoint Board prepare)
open ChoicePairProjection (Task family)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 14500000
set_option maxRecDepth 17000

private def label (i c : Nat) : Nat := 16+3*i+c

def rows : CNF Nat :=
  (List.range 5).map fun i => [(label i 0,true),(label i 1,true),(label i 2,true)]

private def edge (i j x y z : Nat) : CNF Nat :=
  [[(label i 0,false),(label j x,false)],[(label i 1,false),(label j y,false)],
   [(label i 2,false),(label j z,false)]]

private def withWiring (swapped : Bool) : CNF Nat :=
  edge 0 1 2 1 0 ++ edge 0 2 1 0 2 ++ edge 0 3 1 2 0 ++ edge 0 4 1 2 0 ++
    edge 1 2 1 2 0 ++ edge 1 3 2 0 1 ++ edge 1 4 1 0 2 ++
    edge 2 3 1 2 0 ++ (if swapped then edge 2 4 2 0 1 else edge 2 4 0 2 1) ++ edge 3 4 2 0 1

def background : CNF Nat := withWiring false

def raw : CNF Nat := background ++ rows

private def menus := ChoiceFusion.singletonMenus rows

private def boardFor (f : CNF Nat) : Board := Replay.compact f menus

private def task (f : CNF Nat) (i j : Nat) : Task :=
  let board := boardFor f
  (board,(board.1[i]?.getD (0,[]),board.1[j]?.getD (0,[])))

private def after (t : Task) : Board := ChoicePairProjection.project t (ChoicePairProjection.read t)

private def bank (t : Task) := family t.1 (ChoicePairProjection.read t).2.2

private def table (t : Task) := masks t (bank t) (ChoicePairProjection.read t).2.1

private theorem negative_wiring (swap : Bool) : ∀ r ∈ withWiring swap, Replay.negative r = true := by
  have all : (withWiring swap).all Replay.negative = true := by cases swap <;> decide +kernel
  exact List.all_eq_true.mp all

private theorem positive_rows : ∀ d ∈ menus, ∀ p ∈ d, ∀ l ∈ p, l.2 = true := by
  have all : menus.all (fun d => d.all (fun p => p.all Prod.snd)) = true := by decide +kernel
  exact fun d hd p hp l hl => List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all d hd) p hp) l hl

theorem board_replay (swap : Bool) :
    prepare (build (withWiring swap)) menus = boardFor (withWiring swap) :=
  Replay.prepare_compact (negative_wiring swap) positive_rows

theorem retained_coherent_guard_admits :
    let t := task background 0 4
    (ChoicePairProjection.read t).2.2.length = 3 ∧ (table t).length = 6 ∧
      ChoicePairProjection.gate t = none ∧ checked 9 t (ChoicePairProjection.read t) (after t) = true ∧
      (gate 9 t).isSome = true := by
  decide +kernel

private def sample : List Endpoint := [(2,[(22,true)]),(3,[(25,true)]),(4,[(29,true)])]

theorem different_pair_has_explicit_obstruction :
    let t := task background 0 1
    sample.length = 3 ∧ sample ⊆ bank t ∧ coherent (after t) sample ∧ blocked (table t) sample := by
  dsimp only
  have inside : sample.all (bank (task background 0 1)).contains = true := by decide +kernel
  have fits : sample.all (fun e => sample.all (coexist (after (task background 0 1)) e)) = true := by decide +kernel
  have misses : (table (task background 0 1)).all (fun m => sample.any (fun e => !m.contains e)) = true := by
    decide +kernel
  refine ⟨rfl,fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp inside _ h),
    fun a ha b hb => List.all_eq_true.mp (List.all_eq_true.mp fits a ha) b hb,?_⟩
  intro m hm
  obtain ⟨e,he,no⟩ := List.any_eq_true.mp (List.all_eq_true.mp misses m hm)
  exact ⟨e,he,fun yes => Bool.noConfusion (no.symm.trans (congrArg Bool.not (List.contains_iff_mem.mpr yes)))⟩

theorem different_pair_refused :
    let t := task background 0 1
    ChoicePairProjection.gate t = none ∧ hunt (after t) 9 (table t) (bank t) = true ∧ gate 9 t = none := by
  decide +kernel

theorem raw_succeeds : attempt raw = some true := by
  have core : OneMiddle.binaryPart raw = background := by decide +kernel
  have rest : OneMiddle.widePart raw = rows := by decide +kernel
  have fixed : ChoiceDominance.step (build background) rows = none := by decide +kernel
  have live : checkPins (build background) [] = true := by
    change checkPins (build (withWiring false)) [] = true
    rw [Replay.negative_check (negative_wiring false) (pins := []) (by simp)]
    decide +kernel
  unfold attempt
  rw [core,rest]
  dsimp only
  rw [ChoiceDominance.close_of_fixed fixed]
  unfold decideDomains
  rw [ite_eq_left live]
  change fromBoard 9 (prepare (build (withWiring false)) menus) = some true
  rw [board_replay]
  decide +kernel

theorem raw_solves_before_fallback (width localCap cap fallback : Nat) :
    solveCNF width localCap cap fallback raw = some true := by
  simp [solveCNF,raw_succeeds]

def swappedRaw : CNF Nat := withWiring true ++ rows

theorem swapped_pair_refused :
    let t := task (withWiring true) 0 4
    hunt (after t) 9 (table t) (bank t) = true ∧ gate 9 t = none := by
  decide +kernel

theorem swapped_satisfiable : swappedRaw.Satisfiable := by
  refine ⟨fun x => ([16,19,22,25,28] : List Nat).contains x,?_⟩
  decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent.Controls
