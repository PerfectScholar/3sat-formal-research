import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourArticulation

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (induce)
open ColourApexFold.CutFactor (Pieces expand sweep left right left_sublist right_sublist locate locate_valid)

set_option maxRecDepth 19000
set_option maxHeartbeats 2900000

private noncomputable def pieceProduct (g : ColourGraph) (ps : Pieces) : Nat :=
  (ps.map fun vs => (colourings (induce g vs)).card).prod

private theorem expand_count (g : ColourGraph) (vs : List Nat) :
    pieceProduct g (expand g vs) = 3 ^ ((expand g vs).length-1) * (colourings (induce g vs)).card := by
  let h := induce g vs
  cases found : locate (induce g vs) with
  | none => simp [expand,found,pieceProduct]
  | some cut =>
    have leftEq := ColourApexFold.OnePortPeel.induce_twice (g := g) ((left_sublist h cut).subset)
    have rightEq := ColourApexFold.OnePortPeel.induce_twice (g := g) ((right_sublist h cut).subset)
    simp only [expand,found,pieceProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd,Nat.reduceSub,pow_one]
    rw [← leftEq,← rightEq]
    exact (articulation_count (locate_valid found)).symm

private theorem expand_nonempty (g : ColourGraph) (vs : List Nat) : 1 ≤ (expand g vs).length := by
  cases found : locate (induce g vs) <;> simp [expand,found]

private theorem sweep_count (g : ColourGraph) (ps : Pieces) :
    pieceProduct g (sweep g ps) = 3 ^ ((sweep g ps).length-ps.length) * pieceProduct g ps := by
  induction ps with
  | nil => rfl
  | cons vs rest ih =>
    have one := expand_nonempty g vs
    have grown := (ColourApexFold.CutFactor.sweep_progress g rest).1
    have len : (expand g vs).length + (sweep g rest).length - (rest.length+1) =
        ((expand g vs).length-1) + ((sweep g rest).length-rest.length) := by omega
    change pieceProduct g (expand g vs ++ sweep g rest) =
      3 ^ ((expand g vs ++ sweep g rest).length - (rest.length+1)) *
        ((colourings (induce g vs)).card * pieceProduct g rest)
    have combine : pieceProduct g (expand g vs ++ sweep g rest) =
        pieceProduct g (expand g vs) * pieceProduct g (sweep g rest) := by simp [pieceProduct]
    rw [combine,expand_count,ih,List.length_append,len,pow_add]
    ac_rfl

private theorem run_count {g : ColourGraph} (covered : ColourApexFold.PairQuotient.ScopedEdges g) :
    pieceProduct g (ColourApexFold.CutFactor.run g) =
      3 ^ ((ColourApexFold.CutFactor.run g).length-1) * (colourings g).card := by
  let pass := sweep g
  let stages (n : Nat) := (pass^[n]) [g.1]
  have next (n : Nat) : stages (n+1) = sweep g (stages n) := by
    simp only [stages,Function.iterate_succ_apply',pass]
  have positive (n : Nat) : 1 ≤ (stages n).length := by
    induction n with
    | zero => exact Nat.le_refl 1
    | succ n ih =>
      rw [next]
      exact ih.trans (ColourApexFold.CutFactor.sweep_progress g (stages n)).1
  have formula (n : Nat) : pieceProduct g (stages n) = 3 ^ ((stages n).length-1) * (colourings g).card := by
    induction n with
    | zero =>
      have induced : induce g g.1 = g := ColourApexFold.OnePortPeel.induce_self covered
      simp [stages,pieceProduct]
      exact congrArg (fun h => (colourings h).card) induced
    | succ n ih =>
      rw [next]
      have grows := (ColourApexFold.CutFactor.sweep_progress g (stages n)).1
      have seen := positive n
      have exponent : (sweep g (stages n)).length - (stages n).length + ((stages n).length-1) =
          (sweep g (stages n)).length-1 := by omega
      rw [sweep_count,ih,← mul_assoc,← pow_add,exponent]
  exact formula _

theorem factor_count {g : ColourGraph} (distinct : g.1.Nodup)
    (covered : ColourApexFold.PairQuotient.ScopedEdges g) :
    ((ColourApexFold.CutFactor.factor g).map fun vs =>
      (colourings (induce (ColourApexFold.CutFactor.prepare g) vs)).card).prod =
      3 ^ ((ColourApexFold.CutFactor.factor g).length-1) * (colourings g).card := by
  have prepared : ColourApexFold.CutFactor.prepare g = g := by
    unfold ColourApexFold.CutFactor.prepare
    rw [List.dedup_eq_self.mpr distinct]
    exact ColourApexFold.OnePortPeel.induce_self covered
  change pieceProduct (ColourApexFold.CutFactor.prepare g) (ColourApexFold.CutFactor.factor g) = _
  simp only [ColourApexFold.CutFactor.factor,prepared]
  exact run_count covered

def combinePieceCounts (counts : List Nat) : Nat := counts.prod / (counts.tail.map (fun _ => 3)).prod

private theorem product_threes (xs : List Nat) : (xs.map (fun _ => 3)).prod = 3 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.length_cons,pow_succ]
    exact mul_comm _ _

theorem combine_piece_counts (g : ColourGraph) (distinct : g.1.Nodup)
    (covered : ColourApexFold.PairQuotient.ScopedEdges g) :
    combinePieceCounts ((ColourApexFold.CutFactor.factor g).map fun vs =>
      (colourings (induce (ColourApexFold.CutFactor.prepare g) vs)).card) = (colourings g).card := by
  simp only [combinePieceCounts,product_threes,List.length_tail,List.length_map,factor_count distinct covered]
  have positive : 0 < 3 ^ ((ColourApexFold.CutFactor.factor g).length-1) := by positivity
  rw [Nat.mul_div_cancel_left _ positive]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
