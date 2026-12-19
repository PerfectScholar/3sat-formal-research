import ResidualNAEQuadraticTwoSumChecked

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private def twin (i : Nat) : Key := (2*i,2*i+1)

private def blocks (n : Nat) : List Block :=
  (List.range n).map fun i => (twin i,some (twin (i+n)))

private def layout (n : Nat) (rates : Rates) : Layout := ((List.range n).map twin,rates)

private def rows (n : Nat) (lock : Int) (weight : Key → Int) : List Coupling :=
  ((List.range n).map twin).map (uniformRow lock) ++ (pairs (List.range n)).flatMap fun p =>
    [uniformRow (weight p) ((twin p.1).1,(twin p.2).1),
      uniformRow (weight p) ((twin p.1).2,(twin p.2).2)]

private def sixWeight (last : Int) (p : Key) : Int :=
  if p == (0,3) then 22 else if p == (1,4) then 23 else if p == (2,5) then last
  else if p.2 < 3 then 8 else if 3 ≤ p.1 then 16 else 24

private def eightWeight (p : Key) : Int :=
  let base : Int := if p.2 < 4 then 16 else if 4 ≤ p.1 then 48 else 64
  base + if p.2 = p.1+4 then ([-1,-2,-3,6] : List Int)[p.1]?.getD 0 else 0

private def weak := rows 6 (-24) (sixWeight 28)
private def safe := rows 6 (-24) (sixWeight 27)
private def eight := rows 8 (-80) eightWeight

theorem validates_both_separated_layouts :
    verify safe (layout 3 (8,16,24)) (blocks 3) = true ∧
    verify weak (layout 3 (8,16,24)) (blocks 3) = true ∧
    verify eight (layout 4 (16,48,64)) (blocks 4) = true := by decide

theorem outside_edge_fails_validation :
    let es := uniformRow 1 ((twin 0).1,(twin 1).1) :: safe
    verify es (layout 3 (8,16,24)) (blocks 3) = false := by decide

theorem distinct_penalties_require_all_but_two {es : List Coupling} {ps : List Key}
    (different : ps.Pairwise (fun p q => penalty es p ≠ penalty es q))
    (stable : ExceptionSet.Stable es ps) : ps.length ≤ 2 := by
  match ps with
  | [] | [_] | [_,_] => simp
  | p::q::r::tail =>
    obtain ⟨fromP,rest⟩ := List.pairwise_cons.mp different
    obtain ⟨fromQ,_⟩ := List.pairwise_cons.mp rest
    have pq := fromP q List.mem_cons_self
    have pr := fromP r (by simp)
    have qr := fromQ r (by simp)
    rcases stable p (by simp) q (by simp) r (by simp) with h | h | h
    · exact (pq (ExceptionSet.similar_iff.mp h).1).elim
    · exact (pr (ExceptionSet.similar_iff.mp h).1).elim
    · exact (qr (ExceptionSet.similar_iff.mp h).1).elim

private def wideBlocks : List Block := (List.range 42).map (fun i => (twin i,none))
private def wideRows : List Coupling :=
  (List.range 42).map (fun (i : Nat) => uniformRow (-((i : Int)+1)) (twin i))

private def wideBound : Nat := (ExceptionSet.run wideRows (vertices wideBlocks)).2.length

#eval (wideBound,ExceptionSet.Joint.Uniform.capacity (vertices wideBlocks),
  3^wideBound,verify wideRows ([],(0,0,0)) wideBlocks)

private def tests (es : List Coupling) (l : Layout) (bs : List Block) (ts : List Int) :
    Nat × List (Option Bool) :=
  ((compiled es l bs).length,ts.map (decideWith es l bs))

#eval tests safe (layout 3 (8,16,24)) (blocks 3) [-1,0]
#eval tests weak (layout 3 (8,16,24)) (blocks 3) [-3,-2]
#eval tests eight (layout 4 (16,48,64)) (blocks 4) [-1,0]

#print axioms validates_both_separated_layouts
#print axioms outside_edge_fails_validation
#print axioms distinct_penalties_require_all_but_two

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum
