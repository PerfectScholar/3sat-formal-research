import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentReplay
import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceEndpointCover.Controls

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Board Endpoint prepare)
open ChoicePairProjection (Task)
open ChoiceCoherent (Mask blocked coherent coexist hunt masks useFour checked)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 5000000
set_option maxRecDepth 16500

private def ban (a b : Nat) : Clause Nat := [(a,false),(b,false)]

private def choices (i : Nat) : Clause Nat := [(3*i,true),(3*i+1,true),(3*i+2,true)]

def rows : CNF Nat := (List.range 6).map choices

private def groupBan (a i : Nat) : CNF Nat := [ban a (3*i),ban a (3*i+1),ban a (3*i+2)]

private def matchBan (i j : Nat) : CNF Nat :=
  [ban (3*i) (3*j),ban (3*i+1) (3*j+1),ban (3*i+2) (3*j+2)]

def binary : CNF Nat :=
  [ban 0 3,ban 1 4,ban 1 5,ban 2 4,ban 2 5] ++
    groupBan 1 2 ++ groupBan 2 3 ++ groupBan 4 4 ++ groupBan 5 5 ++
      matchBan 2 3 ++ matchBan 3 4 ++ matchBan 4 5 ++ matchBan 5 2

def raw : CNF Nat := binary ++ rows

private def menus := ChoiceFusion.singletonMenus rows

private def board : Board := ChoiceCoherent.Replay.compact binary menus

private def t : Task := (board,(board.1[0]?.getD (0,[]),board.1[1]?.getD (0,[])))

private def view := ChoicePairProjection.read t

private def out := ChoicePairProjection.project t view

private def exterior := ChoicePairProjection.family board view.2.2

private def table := masks t exterior view.2.1

private def sample : List Endpoint := [(2,[(6,true)]),(3,[(10,true)]),(4,[(12,true)]),(5,[(16,true)])]

theorem from_raw_board : prepare (build binary) menus = board := by
  have shape : binary.all ChoiceCoherent.Replay.negative = true := by decide +kernel
  have pos : menus.all (fun m => m.all (fun r => r.all Prod.snd)) = true := by decide +kernel
  exact ChoiceCoherent.Replay.prepare_compact (List.all_eq_true.mp shape)
    (fun m hm r hr l hl => List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pos m hm) r hr) l hl)

theorem raw_stage_unchanged :
    OneMiddle.binaryPart raw = binary ∧ OneMiddle.widePart raw = rows ∧
      ChoiceDominance.step (build binary) rows = none := by
  decide +kernel

theorem sharp_prepared_input :
    let o := build (OneMiddle.binaryPart raw)
    prepare o (ChoiceFusion.singletonMenus (ChoiceDominance.close o (OneMiddle.widePart raw))) = board := by
  dsimp only
  rcases raw_stage_unchanged with ⟨core,wide,stable⟩
  rw [core,wide,ChoiceDominance.close_of_fixed stable]
  exact from_raw_board

theorem single_menu_pass_declines : PairCompatibility.Helly.step board = none := by
  decide +kernel

theorem four_joint_options :
    view.2.1 = [[(0,true)],[(0,true)],[(1,true)],[(2,true)]].zip
      [[(4,true)],[(5,true)],[(3,true)],[(3,true)]] ∧ table.length = 4 := by
  decide +kernel

theorem four_distinct_blocking_rows {picked : List Endpoint} (sub : picked ⊆ exterior)
    (cuts : blocked table picked) : 4 ≤ picked.length := by
  let groups := ([2,3,4,5] : List Nat)
  have possible : groups.all (fun i => table.contains (exterior.filter (fun e => e.1 != i))) = true := by
    decide +kernel
  have contains : groups ⊆ picked.map Prod.fst := by
    intro i hi
    have maskIn := List.contains_iff_mem.mp (List.all_eq_true.mp possible i hi)
    obtain ⟨e,he,eliminates⟩ := cuts _ maskIn
    have fromRow : e.1 = i := by
      by_contra other
      exact eliminates (List.mem_filter.mpr ⟨sub he,by simp [other]⟩)
    exact List.mem_map.mpr ⟨e,he,fromRow⟩
  have different : groups.Nodup := by decide +kernel
  change groups.length ≤ picked.length
  simpa only [List.length_map] using different.length_le_of_subset contains

theorem three_fails_four_finds :
    hunt out 3 table exterior = false ∧ hunt out 4 table exterior = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨picked,sub,_,misses,short⟩ := hunt_iff_short.mp hit
    exact Nat.not_succ_le_self 3 ((four_distinct_blocking_rows sub misses).trans short)
  · have inside : sample.all exterior.contains = true := by decide +kernel
    have legal : sample.all (fun e => sample.all (coexist out e)) = true := by decide +kernel
    have covers : table.all (fun m => sample.any (fun e => !m.contains e)) = true := by decide +kernel
    apply hunt_complete_of_short (picked := sample) (by decide)
    · exact fun _ he => List.contains_iff_mem.mp (List.all_eq_true.mp inside _ he)
    · exact fun e he g hg => List.all_eq_true.mp (List.all_eq_true.mp legal e he) g hg
    · intro m hm
      obtain ⟨e,he,denied⟩ := List.any_eq_true.mp (List.all_eq_true.mp covers m hm)
      exact ⟨e,he,fun yes => Bool.noConfusion (denied.symm.trans (congrArg Bool.not (List.contains_iff_mem.mpr yes)))⟩

theorem raw_pair_uses_four_and_refuses :
    useFour 9 t = true ∧ checked 9 t view out = false := by
  have route : useFour 9 t = true := by decide +kernel
  refine ⟨route,?_⟩
  simp only [checked,route,ite_true]
  change (!hunt out 4 table exterior) = false
  simp [three_fails_four_finds.2]

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceEndpointCover.Controls
