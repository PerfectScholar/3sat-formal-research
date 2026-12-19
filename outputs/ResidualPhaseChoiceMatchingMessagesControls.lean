import ResidualPhaseChoiceMatchingMessages
import ResidualPhaseChoiceMatchingPivotControls

namespace CanonicalResidual.ProjectionWidth.ChoicePair.MatchingMessages.Controls

open Cslib.Logic.PL
open MatchingComponents (piece)

set_option maxHeartbeats 5000000
set_option maxRecDepth 11500

private def stateFrom (ds : List Domain) (accept : Choice → Choice → Bool) : State :=
  let offers := options ds
  (ds,offers.flatMap fun a =>
    (offers.filter fun b => accept a b && accept b a).map (a,·))

private def portal : Domain := ([(0,true),(1,true),(2,true)],0)
private def two : Clause Nat := [(0,true),(1,true)]
private def block : Key := (portal,[1,2])

private def restrictBlock (a b : Choice) : Bool :=
  if a.1 == 0 && b.1 != 0 then
    if b.1 == 1 then b.2.1 == 1 else b.2.1 == (if a.2.1 == 2 then 1 else 0)
  else if a.1 != 0 && b.1 != 0 && a.1 != b.1 then a.2.1 != b.2.1
  else true

def repeatedProfile : State := stateFrom [portal,(two,1),(two,2)] restrictBlock

theorem three_values_two_queries :
    (catalogue repeatedProfile block).length = 2 ∧ portal.1.length = 3 := by decide +kernel

theorem identical_keys :
    (query repeatedProfile block (0,true) == query repeatedProfile block (1,true)) = true := by decide +kernel

theorem distinct_key :
    (query repeatedProfile block (0,true) == query repeatedProfile block (2,true)) = false := by decide +kernel

theorem repeated_profile_answers :
    answers repeatedProfile block = [((0,true),some true),((1,true),some true),((2,true),some false)] := by
  decide +kernel

private def root (free : Bool) : Domain :=
  ((if free then [0,1,2,3] else [1,2,3]).map (·,true),0)

private def arm (i : Nat) : Domain := ([(0,true)],i)

private def armCompatibility (a b : Choice) : Bool :=
  if a.1 == 0 && b.1 != 0 then a.2.1 != b.1 else true

def cascade (free : Bool) : State := stateFrom [root free,arm 1,arm 2,arm 3] armCompatibility

theorem three_successive_projections :
    [ (cascade true).1.length, (advance (cascade true)).1.length,
      (advance (advance (cascade true))).1.length, (sweep (cascade true)).1.length ] = [4,3,2,1] := by
  decide +kernel

theorem free_root_preserved :
    ((sweep (cascade true)).1 == [([(0,true)],0)]) = true := by decide +kernel

theorem no_free_root_refutes : follow (cascade false) = some true := by
  have empty : emptyDomain (sweep (cascade false)) = true := by decide +kernel
  simp [follow,empty]

theorem free_root_accepts : follow (cascade true) = some false := by
  have empty : emptyDomain (sweep (cascade true)) = false := by decide +kernel
  have hit : MatchingComponents.follow (sweep (cascade true)) = some false := by decide +kernel
  simp [follow,empty,hit]

private def outsideRow : Domain := (two,5)

private def unresolved : State :=
  let old := TwoSupport.Barrier.shiftedClique
  let pairs := (options [outsideRow]).flatMap fun a =>
    (options old.1).flatMap fun b => [(a,b),(b,a)]
  (outsideRow :: old.1,old.2 ++ pairs)

private def unresolvedKey : Key := (outsideRow,[0,1,2,3,4])

private theorem unresolved_zero :
    piece (MatchingPivot.pin unresolved (outsideRow,(0,true))) unresolvedKey.2 =
      TwoSupport.Barrier.shiftedClique := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem unresolved_one :
    piece (MatchingPivot.pin unresolved (outsideRow,(1,true))) unresolvedKey.2 =
      TwoSupport.Barrier.shiftedClique := by
  apply beq_iff_eq.mp
  decide +kernel

theorem unknown_message_retained :
    answers unresolved unresolvedKey = [((0,true),none),((1,true),none)] ∧
    ready unresolved (unresolvedKey,answers unresolved unresolvedKey) = false := by
  have old : MatchingPivot.attempt TwoSupport.Barrier.shiftedClique = none := by
    simp [MatchingPivot.attempt,MatchingPivot.Controls.shifted_clique_matching_declines,
      MatchingPivot.Controls.shifted_clique_pivot_declines]
  have catalogueAnswer : answers unresolved unresolvedKey = [((0,true),none),((1,true),none)] := by
    rw [answers_exact]
    change [((0,true),MatchingPivot.attempt (piece (MatchingPivot.pin unresolved (outsideRow,(0,true))) unresolvedKey.2)),
      ((1,true),MatchingPivot.attempt (piece (MatchingPivot.pin unresolved (outsideRow,(1,true))) unresolvedKey.2))] = _
    rw [unresolved_zero,unresolved_one,old]
  exact ⟨catalogueAnswer,by simp [ready,catalogueAnswer]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.MatchingMessages.Controls
