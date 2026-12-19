import ResidualNAEQuadraticCliqueFiveClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Closure.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 5500000

private def star (fifth center : Nat) (weights : List Int) : List Coupling :=
  ([0,1,2,3,fifth].zip weights).map fun (v,w) => ((v,center),w)

private def pair (fifth left right : Nat) : List Coupling :=
  star fifth left [3,1,-1,1,3] ++ star fifth right [-2,1,-1,1,2]

private def source (threshold : Int) : Energy :=
  (threshold,pair 4 6 7 ++ star 5 8 [1,1,2,2,2] ++ star 5 9 [1,1,2,-3,3])

private def cutA : Names := ((0,1,2,3),4)
private def cutB : Names := ((0,1,2,3),5)

private def first (target : Int) : Option Energy := Select.rewriteAt 20 (source target) cutA

private def second (target : Int) : Option Energy :=
  (first target).bind (fun r => Select.rewriteAt 20 r cutB)

theorem two_rewrites_exact {target : Int} {r : Energy} (h : second target = some r) :
    Iteration.Feasible r ↔ Iteration.Feasible (source target) := by
  have a : Ordered cutA := by unfold Ordered FourBoundary.Ordered cutA; decide
  have b : Ordered cutB := by unfold Ordered FourBoundary.Ordered cutB; decide
  cases mid : first target with
  | none => simp [second,mid] at h
  | some e =>
    have further : Select.rewriteAt 20 e cutB = some r := by simpa [second,mid] using h
    exact (Select.rewrite_exact b further).trans (Select.rewrite_exact a mid)

private def complementary (rows : List (Bool × Bool × Bool)) : CNF Nat :=
  rows.flatMap fun (a,b,c) => [[(0,a),(1,b),(2,c)],[(0,!a),(1,!b),(2,!c)]]

#guard solve (complementary [(true,true,true)]) = some true
#guard solve (complementary [(true,true,true),(true,true,false),(true,false,true),(true,false,false)]) = some false

/-- info: (2, some (17, 1), some 12) -/
#guard_msgs in
#eval let original := source (-20)
      let once := first (-20)
      (Select.selectedScale (128*20) 20 original cutA,
        once.map (fun r => (r.2.length,Select.selectedScale (128*20) 20 r cutB)),
        once.bind (fun r => (Select.rewriteAt 20 r cutB).map (fun rr => rr.2.length)))

#print axioms two_rewrites_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Closure.Controls
