import ResidualPhaseChoiceHellyShortTail

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Controls

open ChoicePair (Choice Domain State options)
open BinaryAffine (Lit)
open Anchored (Data Triple)

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private def main : Lit := (0,true)
private def spare : Lit := (1,true)
private def chosen (i : Nat) : Choice := (i,main)
private def pivot (width : Nat) : Domain := ((List.range width).map (·,true),0)
private def rows (width : Nat) : List Domain :=
  pivot width :: (List.range' 1 width).map (fun i => ((if i = 4 then [main,spare] else [main]),i))

private def directed (cut : Bool) (a b : Choice) : Bool :=
  if a.1 == 0 && b.1 != 0 then b.2 != main || a.2.1 + 1 != b.1
  else !(cut && a == chosen 4 && b == chosen 5)

private def fixture (width : Nat) (cut : Bool) : State :=
  let ds := rows width
  let pool := options ds
  (ds,pool.flatMap fun a => (pool.filter fun b => directed cut a b && directed cut b a).map (a,·))

private def data (width : Nat) (cut : Bool) : Data :=
  let out := project (fixture width cut) (pivot width)
  trim (((fixture width cut).2,pivot width),(out.2,options out.1))

/- These closed replay tables avoid evaluating the same projected relation inside each Boolean query. -/
private def exterior5 : ChoicePair.Relation :=
  [((0,0,true),(0,0,true)),((0,0,true),(0,1,true)),((0,0,true),(0,2,true)),((0,0,true),(0,3,true)),((0,0,true),(0,4,true)),((0,0,true),(2,0,true)),((0,0,true),(3,0,true)),((0,0,true),(4,0,true)),((0,0,true),(4,1,true)),((0,0,true),(5,0,true)),
   ((0,1,true),(0,0,true)),((0,1,true),(0,1,true)),((0,1,true),(0,2,true)),((0,1,true),(0,3,true)),((0,1,true),(0,4,true)),((0,1,true),(1,0,true)),((0,1,true),(3,0,true)),((0,1,true),(4,0,true)),((0,1,true),(4,1,true)),((0,1,true),(5,0,true)),
   ((0,2,true),(0,0,true)),((0,2,true),(0,1,true)),((0,2,true),(0,2,true)),((0,2,true),(0,3,true)),((0,2,true),(0,4,true)),((0,2,true),(1,0,true)),((0,2,true),(2,0,true)),((0,2,true),(4,0,true)),((0,2,true),(4,1,true)),((0,2,true),(5,0,true)),
   ((0,3,true),(0,0,true)),((0,3,true),(0,1,true)),((0,3,true),(0,2,true)),((0,3,true),(0,3,true)),((0,3,true),(0,4,true)),((0,3,true),(1,0,true)),((0,3,true),(2,0,true)),((0,3,true),(3,0,true)),((0,3,true),(4,1,true)),((0,3,true),(5,0,true)),
   ((0,4,true),(0,0,true)),((0,4,true),(0,1,true)),((0,4,true),(0,2,true)),((0,4,true),(0,3,true)),((0,4,true),(0,4,true)),((0,4,true),(1,0,true)),((0,4,true),(2,0,true)),((0,4,true),(3,0,true)),((0,4,true),(4,0,true)),((0,4,true),(4,1,true)),
   ((1,0,true),(0,1,true)),((1,0,true),(0,2,true)),((1,0,true),(0,3,true)),((1,0,true),(0,4,true)),((1,0,true),(1,0,true)),((1,0,true),(2,0,true)),((1,0,true),(3,0,true)),((1,0,true),(4,0,true)),((1,0,true),(4,1,true)),((1,0,true),(5,0,true)),
   ((2,0,true),(0,0,true)),((2,0,true),(0,2,true)),((2,0,true),(0,3,true)),((2,0,true),(0,4,true)),((2,0,true),(1,0,true)),((2,0,true),(2,0,true)),((2,0,true),(3,0,true)),((2,0,true),(4,0,true)),((2,0,true),(4,1,true)),((2,0,true),(5,0,true)),
   ((3,0,true),(0,0,true)),((3,0,true),(0,1,true)),((3,0,true),(0,3,true)),((3,0,true),(0,4,true)),((3,0,true),(1,0,true)),((3,0,true),(2,0,true)),((3,0,true),(3,0,true)),((3,0,true),(4,0,true)),((3,0,true),(4,1,true)),((3,0,true),(5,0,true)),
   ((4,0,true),(0,0,true)),((4,0,true),(0,1,true)),((4,0,true),(0,2,true)),((4,0,true),(0,4,true)),((4,0,true),(1,0,true)),((4,0,true),(2,0,true)),((4,0,true),(3,0,true)),((4,0,true),(4,0,true)),((4,0,true),(4,1,true)),((4,0,true),(5,0,true)),
   ((4,1,true),(0,0,true)),((4,1,true),(0,1,true)),((4,1,true),(0,2,true)),((4,1,true),(0,3,true)),((4,1,true),(0,4,true)),((4,1,true),(1,0,true)),((4,1,true),(2,0,true)),((4,1,true),(3,0,true)),((4,1,true),(4,0,true)),((4,1,true),(4,1,true)),((4,1,true),(5,0,true)),
   ((5,0,true),(0,0,true)),((5,0,true),(0,1,true)),((5,0,true),(0,2,true)),((5,0,true),(0,3,true)),((5,0,true),(1,0,true)),((5,0,true),(2,0,true)),((5,0,true),(3,0,true)),((5,0,true),(4,0,true)),((5,0,true),(4,1,true)),((5,0,true),(5,0,true))]
private def exterior6 : ChoicePair.Relation :=
  [((0,0,true),(0,0,true)),((0,0,true),(0,1,true)),((0,0,true),(0,2,true)),((0,0,true),(0,3,true)),((0,0,true),(0,4,true)),((0,0,true),(0,5,true)),((0,0,true),(2,0,true)),((0,0,true),(3,0,true)),((0,0,true),(4,0,true)),((0,0,true),(4,1,true)),((0,0,true),(5,0,true)),((0,0,true),(6,0,true)),
   ((0,1,true),(0,0,true)),((0,1,true),(0,1,true)),((0,1,true),(0,2,true)),((0,1,true),(0,3,true)),((0,1,true),(0,4,true)),((0,1,true),(0,5,true)),((0,1,true),(1,0,true)),((0,1,true),(3,0,true)),((0,1,true),(4,0,true)),((0,1,true),(4,1,true)),((0,1,true),(5,0,true)),((0,1,true),(6,0,true)),
   ((0,2,true),(0,0,true)),((0,2,true),(0,1,true)),((0,2,true),(0,2,true)),((0,2,true),(0,3,true)),((0,2,true),(0,4,true)),((0,2,true),(0,5,true)),((0,2,true),(1,0,true)),((0,2,true),(2,0,true)),((0,2,true),(4,0,true)),((0,2,true),(4,1,true)),((0,2,true),(5,0,true)),((0,2,true),(6,0,true)),
   ((0,3,true),(0,0,true)),((0,3,true),(0,1,true)),((0,3,true),(0,2,true)),((0,3,true),(0,3,true)),((0,3,true),(0,4,true)),((0,3,true),(0,5,true)),((0,3,true),(1,0,true)),((0,3,true),(2,0,true)),((0,3,true),(3,0,true)),((0,3,true),(4,1,true)),((0,3,true),(5,0,true)),((0,3,true),(6,0,true)),
   ((0,4,true),(0,0,true)),((0,4,true),(0,1,true)),((0,4,true),(0,2,true)),((0,4,true),(0,3,true)),((0,4,true),(0,4,true)),((0,4,true),(0,5,true)),((0,4,true),(1,0,true)),((0,4,true),(2,0,true)),((0,4,true),(3,0,true)),((0,4,true),(4,0,true)),((0,4,true),(4,1,true)),((0,4,true),(6,0,true)),
   ((0,5,true),(0,0,true)),((0,5,true),(0,1,true)),((0,5,true),(0,2,true)),((0,5,true),(0,3,true)),((0,5,true),(0,4,true)),((0,5,true),(0,5,true)),((0,5,true),(1,0,true)),((0,5,true),(2,0,true)),((0,5,true),(3,0,true)),((0,5,true),(4,0,true)),((0,5,true),(4,1,true)),((0,5,true),(5,0,true)),
   ((1,0,true),(0,1,true)),((1,0,true),(0,2,true)),((1,0,true),(0,3,true)),((1,0,true),(0,4,true)),((1,0,true),(0,5,true)),((1,0,true),(1,0,true)),((1,0,true),(2,0,true)),((1,0,true),(3,0,true)),((1,0,true),(4,0,true)),((1,0,true),(4,1,true)),((1,0,true),(5,0,true)),((1,0,true),(6,0,true)),
   ((2,0,true),(0,0,true)),((2,0,true),(0,2,true)),((2,0,true),(0,3,true)),((2,0,true),(0,4,true)),((2,0,true),(0,5,true)),((2,0,true),(1,0,true)),((2,0,true),(2,0,true)),((2,0,true),(3,0,true)),((2,0,true),(4,0,true)),((2,0,true),(4,1,true)),((2,0,true),(5,0,true)),((2,0,true),(6,0,true)),
   ((3,0,true),(0,0,true)),((3,0,true),(0,1,true)),((3,0,true),(0,3,true)),((3,0,true),(0,4,true)),((3,0,true),(0,5,true)),((3,0,true),(1,0,true)),((3,0,true),(2,0,true)),((3,0,true),(3,0,true)),((3,0,true),(4,0,true)),((3,0,true),(4,1,true)),((3,0,true),(5,0,true)),((3,0,true),(6,0,true)),
   ((4,0,true),(0,0,true)),((4,0,true),(0,1,true)),((4,0,true),(0,2,true)),((4,0,true),(0,4,true)),((4,0,true),(0,5,true)),((4,0,true),(1,0,true)),((4,0,true),(2,0,true)),((4,0,true),(3,0,true)),((4,0,true),(4,0,true)),((4,0,true),(4,1,true)),((4,0,true),(5,0,true)),((4,0,true),(6,0,true)),
   ((4,1,true),(0,0,true)),((4,1,true),(0,1,true)),((4,1,true),(0,2,true)),((4,1,true),(0,3,true)),((4,1,true),(0,4,true)),((4,1,true),(0,5,true)),((4,1,true),(1,0,true)),((4,1,true),(2,0,true)),((4,1,true),(3,0,true)),((4,1,true),(4,0,true)),((4,1,true),(4,1,true)),((4,1,true),(5,0,true)),((4,1,true),(6,0,true)),
   ((5,0,true),(0,0,true)),((5,0,true),(0,1,true)),((5,0,true),(0,2,true)),((5,0,true),(0,3,true)),((5,0,true),(0,5,true)),((5,0,true),(1,0,true)),((5,0,true),(2,0,true)),((5,0,true),(3,0,true)),((5,0,true),(4,0,true)),((5,0,true),(4,1,true)),((5,0,true),(5,0,true)),((5,0,true),(6,0,true)),
   ((6,0,true),(0,0,true)),((6,0,true),(0,1,true)),((6,0,true),(0,2,true)),((6,0,true),(0,3,true)),((6,0,true),(0,4,true)),((6,0,true),(1,0,true)),((6,0,true),(2,0,true)),((6,0,true),(3,0,true)),((6,0,true),(4,0,true)),((6,0,true),(4,1,true)),((6,0,true),(5,0,true)),((6,0,true),(6,0,true))]
private def replayEdges (width : Nat) (cut : Bool) : ChoicePair.Relation :=
  let all := if width = 5 then exterior5 else exterior6
  if cut then all.filter (fun e => e != (chosen 4,chosen 5) && e != (chosen 5,chosen 4)) else all

private def replayData (width : Nat) (cut : Bool) : Data :=
  let rel := replayEdges width cut
  ((rel,pivot width),(rel,(List.range' 1 width).map chosen))

private theorem replay5Cut : data 5 true = replayData 5 true := by rfl
private theorem replay5Full : data 5 false = replayData 5 false := by rfl
private theorem replay6Cut : data 6 true = replayData 6 true := by rfl
private theorem replay6Full : data 6 false = replayData 6 false := by rfl

private def core : Triple := (chosen 1,chosen 2,chosen 3)
private def witnesses : Witnesses := ((0,true),(1,true),(2,true))

theorem the_two_individual_blockers_keep_the_same_pivot_support :
    (narrow (data 5 true) core witnesses).1.2.1 = [(3,true),(4,true)] ∧
      (narrow (data 5 true) core witnesses).2.2 = [chosen 4,chosen 5] ∧
      (narrow (data 5 false) core witnesses).2.2 = [chosen 4,chosen 5] := by
  rw [replay5Cut,replay5Full]
  decide +kernel

theorem the_old_scan_rejects_the_pivot_after_the_cut : Critical.critical (fixture 5 true) (pivot 5) = false := by
  have a : chosen 1 ∈ (replayData 5 true).2.2 := by decide +kernel
  have b : chosen 2 ∈ (replayData 5 true).2.2 := by decide +kernel
  have c : chosen 3 ∈ (replayData 5 true).2.2 := by decide +kernel
  have fails : Critical.checkTriple (replayData 5 true) core = false := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro yes
  change Critical.checkActive (data 5 true) = true at yes
  rw [replay5Cut] at yes
  have good : Critical.checkTriple (replayData 5 true) core = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp yes _ a) _ b) _ c
  rw [fails] at good
  contradiction

theorem restoring_the_edge_makes_the_two_blockers_coexist :
    resolves (data 5 true) core witnesses = true ∧ resolves (data 5 false) core witnesses = false := by
  rw [replay5Cut,replay5Full]
  decide +kernel

theorem three_survivors_are_also_decided_exactly :
    (narrow (data 6 true) core witnesses).1.2.1 = [(3,true),(4,true),(5,true)] ∧
      resolves (data 6 true) core witnesses = true ∧ resolves (data 6 false) core witnesses = false := by
  rw [replay6Cut,replay6Full]
  decide +kernel

theorem the_five_option_pivot_passes_the_whole_refined_check : refined (fixture 5 true) (pivot 5) = true := by
  change checkActive (data 5 true) = true
  rw [replay5Cut]
  decide +kernel

theorem the_five_option_pivot_is_the_first_row_eliminated :
    advance (fixture 5 true) = project (fixture 5 true) (pivot 5) := by
  have anyEmpty : ChoicePair.emptyDomain (fixture 5 true) = false := by decide +kernel
  have good : eligible (fixture 5 true) (pivot 5) = true := by simp [eligible,the_five_option_pivot_passes_the_whole_refined_check]
  have chosenRow : pick (fixture 5 true) = some (pivot 5) := by
    change (pivot 5 :: _).find? (eligible (fixture 5 true)) = some (pivot 5)
    simp [good]
  simp [advance,anyEmpty,chosenRow]

theorem the_projected_fixture_is_accepted : finish (project (fixture 5 true) (pivot 5)) = some false := by
  have equal : project (fixture 5 true) (pivot 5) = ((rows 5).drop 1,replayEdges 5 true) := by rfl
  rw [equal]
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.Controls
