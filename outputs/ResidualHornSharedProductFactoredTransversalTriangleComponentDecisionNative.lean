import ResidualHornSharedProductFactoredTransversalTriangleComponentDecision
import ResidualHornSharedProductFactoredTransversalTriangleComponentMassNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Query encQuery weight_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev D := encPair G R
private abbrev P := encPair D C
private abbrev A := encOption encRatio
private abbrev As := encList A
private abbrev Rs := encList encRatio

attribute [local irreducible] ConditionalMass.condition in
theorem conditional_with_poly {measure : Measure} (machine : ComputableInPolyTime measure encQuery A) :
    ComputableInPolyTime (fun p : (Equations × Clause Nat) × CNF Nat =>
      conditionalWith measure p.1.1 p.1.2 p.2) P A := by
  let T := encPair D encQuery
  let input := (fst D C).prod ((ConditionalMass.condition_poly.comp (fst D C)).prod (snd D C))
  let localQuery := snd D encQuery
  let live := XORSAT.computableInPolyTime_solve.comp localQuery.fst'
  let localMass := machine.comp localQuery
  let numerator := binary_mul' ((weight_poly 3).comp (fst T encRatio).fst') (snd T encRatio).fst'
  let denominator := binary_mul' (const (encOut := N) 8) (snd T encRatio).snd'
  let charge := optionMapWithInput (f := fun (p : (Equations × Clause Nat) × Query) (v : Ratio) =>
    (AffineClauseVolume.weight 3 p.1.1 p.1.2 * v.1,8*v.2)) localMass (numerator.prod denominator)
  exact ((live.ite charge (const (some (0,1)))).comp input).of_enc_eq (fun _ => by
    rw [conditionalWith]
    rfl)

theorem conditional_ratio_poly :
    ComputableInPolyTime (fun p : (Equations × Clause Nat) × CNF Nat =>
      conditionalRatio p.1.1 p.1.2 p.2) P A :=
  conditional_with_poly survival_poly

theorem offers_with_poly {measure : Measure} (machine : ComputableInPolyTime measure encQuery A) :
    ComputableInPolyTime (fun q : Query => offersWith measure q.1 q.2) encQuery As := by
  let I := encPair R encUnary
  let input := fst encQuery I
  let picked := snd encQuery I
  let indexed := (zipIdx R).comp (snd G C)
  let rest := listDropWithInput input.snd' (unary_add' picked.snd' (const (encOut := encUnary) 1))
  exact mapWithInput (f := fun (q : Query) (i : Clause Nat × Nat) =>
    conditionalWith measure q.1 i.1 (q.2.drop (i.2+1))) indexed
    ((conditional_with_poly machine).comp ((input.fst'.prod picked.fst').prod rest))

theorem offers_poly : ComputableInPolyTime (fun q : Query => offers q.1 q.2) encQuery As :=
  offers_with_poly survival_poly

theorem denominator_poly : ComputableInPolyTime denominator Rs N :=
  binary_prod.comp (map (snd N N))

theorem sum_ratios_poly : ComputableInPolyTime sumRatios Rs encRatio := by
  let T := encPair Rs N
  let arg := fst T encRatio
  let ratio := snd T encRatio
  let scaled := binary_mul' ratio.fst' (binary_div' arg.snd' ratio.snd')
  let numer := binary_sum.comp (mapWithInput (f := fun (p : List Ratio × Nat) (r : Ratio) =>
    r.1*(p.2/r.2)) (fst Rs N) scaled)
  exact (numer.prod (snd Rs N)).comp ((id' (encIn := Rs)).prod denominator_poly)

theorem report_poly : ComputableInPolyTime report As A := by
  let all := allWithInput (test := fun (_ : List (Option Ratio)) v => v.isSome)
    (id' (encIn := As)) (optionIsSome (snd As A))
  let values := ComputableInPolyTime.map
    (optionGetDWithInput (id' (encIn := A)) (const (encOut := encRatio) (0,1)))
  exact all.ite ((optionSome encRatio).comp (sum_ratios_poly.comp values)) (const none)

theorem total_with_poly {measure : Measure} (machine : ComputableInPolyTime measure encQuery A) :
    ComputableInPolyTime (totalWith measure) encQuery A :=
  report_poly.comp (offers_with_poly machine)

theorem total_poly : ComputableInPolyTime total encQuery A :=
  total_with_poly survival_poly

attribute [local irreducible] XORSAT.solve AffineClauseVolume.fits totalWith in
theorem solve_with_poly {measure : Measure} (machine : ComputableInPolyTime measure encQuery A) :
    ComputableInPolyTime (solveWith measure) encQuery (encOption encBool) := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let w := snd encQuery encRatio
  let verdict := optionMapWithInput (f := fun (_ : Query) (v : Ratio) => decide (v.1 < v.2))
    (total_with_poly machine) (binary_lt' w.fst' w.snd')
  exact live.ite (AffineClauseVolume.fits_poly.ite verdict (const none)) (const (some false))

theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) :=
  solve_with_poly survival_poly

attribute [local irreducible] solveWith ConditionalMass.solveCNF in
theorem solve_cnf_poly : ComputableInPolyTime solveCNF C (encOption encBool) :=
  (BinaryTorsoPath.Mixed.orElse_poly (solve_poly.comp ((const (encOut := G) []).prod id'))
    ConditionalMass.solve_cnf_poly).of_enc_eq (fun _ => by rw [solveCNF]; rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
