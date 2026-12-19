import ResidualChoiceReservationPrefixesNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationPrefixes

open ConflictTransversal ConflictTransversal.ClassRelaxation Cslib.Logic.PL

def depthThree : CNF Nat :=
  [[(3,false),(4,true),(1,false)],[(2,false)],[(2,false)],[(4,true),(3,false)],[(4,false)],[(3,true),(1,true),(2,true)],[(1,true)]]

theorem depthThree_shape : Shape (labeled depthThree) := by
  apply labeled_shape
  · simp [depthThree]
  · intro v
    by_cases range : v < 5
    · interval_cases v <;> decide +kernel
    · have vars : depthThree.vars = [3,4,1,2,2,4,3,4,3,1,2,1] := by
        decide +kernel
      rw [vars]
      have absent : v ∉ ([3,4,1,2,2,4,3,4,3,1,2,1] : List Nat) := by
        intro inside
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
        omega
      rw [List.count_eq_zero.mpr absent]
      decide

private def bySite (i a j b c : Nat) : Pair :=
  ((i,((i,a),Sum.inl c)),(j,((j,b),Sum.inl c)))

private def candidatesAtThree : Plan :=
  [bySite 0 0 3 1 3,bySite 0 1 3 0 4,bySite 1 0 2 0 2,bySite 5 1 6 0 1]

private def incompatible (e : Pair) : Bool := key e == Sum.inl 4 || key e == Sum.inl 1

private def compatible (e : Pair) : Bool := key e == Sum.inl 3 || key e == Sum.inl 1

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem same_rows_different_prefix_ranks :
    let q := labeled depthThree
    let all := HallProbe.candidates q 3
    let bad := all.filter incompatible
    let good := all.filter compatible
    measure q 3 = some 3 ∧ HallProbe.fullCore q = List.range 7 ∧ all.length = 4 ∧
      all.all (fun e => passes q [e] 2) = true ∧ bad.length = 2 ∧ good.length = 2 ∧
      occupied bad = occupied good ∧ clean bad = true ∧
      passes q bad 1 = false ∧ passes q good 1 = true ∧
      (all.filter (fun e => clean (e :: bad))).length = 1 := by
  dsimp only
  have measured : measure (labeled depthThree) 3 = some 3 := by decide +kernel
  have unbounded : measure (labeled depthThree) (labeled depthThree).1.1.length = some 3 := by decide +kernel
  have retained : HallProbe.core (labeled depthThree) 3 = List.range 7 := by decide +kernel
  have full : HallProbe.fullCore (labeled depthThree) = List.range 7 := by
    simpa [HallProbe.fullCore,unbounded] using retained
  have pairs : HallProbe.candidates (labeled depthThree) 3 = candidatesAtThree := by
    unfold HallProbe.candidates
    rw [retained]
    decide +kernel
  refine ⟨measured,full,?_⟩
  rw [pairs]
  decide +kernel

theorem depthThree_satisfiable : HasTransversal (labeled depthThree).1 := by
  change HasTransversal (ConflictTransversal.encode depthThree)
  rw [ConflictTransversal.encode_exact]
  exact ⟨fun v => v == 1,by decide +kernel⟩

theorem depthThree_solved : solveTrimmed 3 (labeled depthThree) = some true := by
  have measured : measure (labeled depthThree) 3 = some 3 := same_rows_different_prefix_ranks.1
  have answer : Deficit.solve 3 (labeled depthThree) = some (Deficit.search (labeled depthThree) 3) := by
    simp [Deficit.solve,measured]
  have yes := (solve_sound depthThree_shape answer).mpr depthThree_satisfiable
  rw [solveTrimmed_same depthThree_shape 3,answer,yes]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.ReservationPrefixes
