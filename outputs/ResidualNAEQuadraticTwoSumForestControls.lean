import ResidualNAEQuadraticTwoSumForestBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def leaves : List Key := (List.range 5).map (fun i => twin (i+1))
private def root : Key := twin 0
private def star : Plan := leaves.foldl (fun a p => .attach a (.atom p)) (.atom root)
private def zero : Layout := ([],(0,0,0))

private def linked (p q : Key) (w : Int) : List Coupling :=
  [uniformRow w (p.1,q.1),uniformRow w (p.2,q.2)]

private def starRows (lockRoot lockLeaf : Int) : List Coupling :=
  uniformRow lockRoot root :: (leaves.map (uniformRow lockLeaf) ++
    (List.range 5).flatMap (fun i => linked root (twin (i+1)) ((i : Int)+1)))

private def safe := starRows (-5) (-5)
private def heavy := starRows (-1) (-3)
private def extra := linked (twin 1) (twin 2) 1 ++ safe

theorem six_pair_star_outside_degree_two : ¬ ∃ l, Sparse.BoundedDegree 2 safe star.keys l := by
  rintro ⟨l,fit⟩
  have rows : (leaves.all fun x => leaves.all fun y => (bias safe root x != bias safe root y) || (x == y)) = true := by decide
  have injective p (hp : p ∈ leaves) q (hq : q ∈ leaves) (eq : bias safe root p = bias safe root q) : p = q := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp rows p hp) q hq
    simpa [eq] using h
  have size := distinct_row_bound (peers := leaves) (by decide) (show leaves ⊆ star.keys from by
    intro p hp
    exact List.mem_cons_of_mem root hp) (show root ∈ star.keys from by decide) (by decide) injective fit
  change 5 ≤ 2+2 at size
  omega

theorem rejects_second_cross_edge : check safe zero star = true ∧ check extra zero star = false := by decide

theorem rejects_stack_underflow : solve safe zero star.keys [none] 0 = none := by rfl

#eval do
  let small := [-1,0].map (solve safe zero star.keys star.program)
  let large := [-5,-4].map (solve heavy zero star.keys star.program)
  let invalid := solve extra zero star.keys star.program 0
  unless small == [some false,some true] && large == [some false,some true] && invalid == none do
    throw (IO.userError "unexpected star cutoff or second cross-edge result")
  IO.println (star.keys,star.program,small,large,invalid)

#eval do
  let runGate (t : Int) := (recognizePlan zero star (t,safe)).map fun (q : Energy) => (q.1,q.2.length)
  let contracted := (runGate (-60),runGate (-61))
  unless contracted == (some (-30,5),some (-31,5)) do
    throw (IO.userError "unexpected six-pair star contraction")
  IO.println (safe.length,contracted)

#print axioms six_pair_star_outside_degree_two
#print axioms rejects_second_cross_edge
#print axioms rejects_stack_underflow

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
