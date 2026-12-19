import ResidualNAEQuadraticTwoSumMatchEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

set_option maxRecDepth 19000
set_option maxHeartbeats 9000000

private def twin (i : Nat) : Key := (2*i,2*i+1)

private def roster (n : Nat) : List Key := (List.range n).map twin

private def rows (n : Nat) (lock : Int) (weight : Key → Int) : List Coupling :=
  (roster n).map (uniformRow lock) ++ (pairs (List.range n)).flatMap fun p =>
    [uniformRow (weight p) ((twin p.1).1,(twin p.2).1),
      uniformRow (weight p) ((twin p.1).2,(twin p.2).2)]

private def eightWeight (p : Key) : Int :=
  let base : Int := if p.2 < 4 then 16 else if 4 ≤ p.1 then 48 else 64
  base + if p.2 = p.1+4 then ([-1,-2,-3,6] : List Int)[p.1]?.getD 0 else 0

private def eight := rows 8 (-80) eightWeight

private def noTemplate := rows 4 (-10) (fun p => (4*p.1+p.2 : Nat))

private def wide := (List.range 42).map
  (fun (i : Nat) => uniformRow (-((i : Int)+1)) (twin i))

theorem all_distinct_four_unresolved : discover noTemplate (roster 4) = none := by decide

theorem all_distinct_four_outside_class : ¬ ∃ l, DegreeOne noTemplate (roster 4) l := by
  rintro ⟨l,yes⟩
  have sym : RootDebit.symmetricBias noTemplate (roster 4) = true := by decide
  have unique : (roster 4).Nodup := by decide
  obtain ⟨q,hq⟩ := discover_complete sym unique yes
  rw [all_distinct_four_unresolved] at hq
  cases hq

private def showLayout (es : List Coupling) (ps : List Key) : Option (Layout × List Block) :=
  (discover es ps).map (fun l => (l,blocks es ps l))

private def trial (t : Int) : Option (Int × Nat × Option Bool) :=
  (recognizeMatching (t,eight)).map (fun q => (q.1,q.2.length,Iteration.terminalWithin 8 q))

#eval (firstLayout eight (roster 8) (smallSides (roster 8)),showLayout eight (roster 8),
  solve eight (roster 8) (-1),solve eight (roster 8) 0,trial (-1920),trial (-1921))

#eval (discover wide (roster 42)).map (fun l => (l,(blocks wide (roster 42) l).length))

#eval (discover noTemplate (roster 4),solve noTemplate (roster 4) (-1))

#print axioms all_distinct_four_unresolved
#print axioms all_distinct_four_outside_class

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
