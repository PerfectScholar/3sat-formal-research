import ResidualNAEQuadraticCliqueSymmetricPairUniformEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster (n : Nat) : List Key := (List.range n).map twin

private def rows (n : Nat) (lock : Int) (weight : Key → Int) : List Coupling :=
  (roster n).map (uniformRow lock) ++ (pairs (List.range n)).flatMap fun p =>
    [uniformRow (weight p) ((twin p.1).1,(twin p.2).1),
      uniformRow (weight p) ((twin p.1).2,(twin p.2).2)]

private def sixWeight (last : Int) (p : Key) : Int :=
  if p == (0,3) then 22 else if p == (1,4) then 23 else if p == (2,5) then last
  else if p.2 < 3 then 8 else if 3 ≤ p.1 then 16 else 24

private def eightWeight (p : Key) : Int :=
  let base : Int := if p.2 < 4 then 16 else if 4 ≤ p.1 then 48 else 64
  base + if p.2 = p.1+4 then ([-1,-2,-3,6] : List Int)[p.1]?.getD 0 else 0

private def six (last : Int) := rows 6 (-24) (sixWeight last)
private def eight := rows 8 (-80) eightWeight

private def secondWidths : Nat × Nat :=
  let ps := roster 6
  let es := six 27
  let layer := (advance (capacity ps) es ps start).2
  let scanned := review es ps layer
  let raw := scanned.flatMap fun r => r.2.elim [] (fun block => block.map (extend ps r.1))
  (raw.length,(grow ps scanned).length)

theorem merges_before_next_review : secondWidths.2 < secondWidths.1 := by decide

theorem bank_threshold : codes 26 3 = none ∧ (codes 27 3).map List.length = some 14 := by decide

theorem distinguishes_six_obstructions :
    solve (six 27) (roster 6) (-1) = some false ∧
    solve (six 28) (roster 6) (-2) = some true ∧
    solve (six 28) (roster 6) (-3) = some false := by decide

theorem four_pins_beyond_fixed_search :
    (select 3 eight (roster 8)).isNone = true ∧
    (choose (capacity (roster 8)) eight (roster 8)).map List.length = some 4 := by decide

theorem four_pin_threshold :
    solve eight (roster 8) (-1) = some false ∧
    solve eight (roster 8) 0 = some true := by decide

private def solveEight (t : Int) : Option (Int × Nat × Option Bool) :=
  (recognizeUniform (t,eight)).map (fun q => (q.1,q.2.length,Iteration.terminalWithin 8 q))

#eval (secondWidths, select 3 eight (roster 8), choose (capacity (roster 8)) eight (roster 8),
  Pinned.combinedPin eight (roster 8), (codes 81 4).map List.length, (eight.length),
  solveEight (-1920), solveEight (-1921))

#print axioms merges_before_next_review
#print axioms bank_threshold
#print axioms distinguishes_six_obstructions
#print axioms four_pins_beyond_fixed_search
#print axioms four_pin_threshold

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
