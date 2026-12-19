import ResidualHornSharedProductFactoredTransversalTriangleConditionalMass
import ResidualHornSharedProductFactoredTransversalTriangleOverlapPeelNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ConditionalMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Query encQuery deny_poly weight_poly)
open AffineClauseVolume.BoundedOverlap (shallow_poly singleWeight_poly doubleWeight_poly)
open OverlapPeel (totalWith total_with_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption N
private abbrev D := encPair G R
private abbrev P := encPair D C
private abbrev Base := (Equations × Row) × CNF Nat

private theorem otherwise_nat {A : Type} {E : A ↪ List Bool} {first next : A → Option Nat}
    (a : ComputableInPolyTime first E O) (b : ComputableInPolyTime next E O) :
    ComputableInPolyTime (fun p => (first p).orElse (fun _ => next p)) E O := by
  let keep := (optionSome N).comp (snd E N)
  exact (optionElimWithInput (body := fun (_ : A) v => some v) a b keep).of_enc_eq
    (fun p => by cases first p <;> rfl)

theorem condition_poly :
    ComputableInPolyTime (fun p : Equations × Row => condition p.1 p.2) D G :=
  listAppend' (deny_poly.comp (snd G R)) (fst G R)

attribute [local irreducible] AffineClauseVolume.BoundedOverlap.shallow
  AffineClauseVolume.BoundedOverlap.singleWeight AffineClauseVolume.BoundedOverlap.doubleWeight in
theorem pair_survival_poly : ComputableInPolyTime pairSurvival encQuery O := by
  let plus := binary_add' (const (encOut := N) 64) doubleWeight_poly
  let raw := binary_sub' plus singleWeight_poly
  let bounded := binary_min' raw (const (encOut := N) 64)
  exact shallow_poly.ite ((optionSome N).comp bounded) (const none)

attribute [local irreducible] OverlapPeel.totalWith pairSurvival in
theorem survival_poly : ComputableInPolyTime survival encQuery O := by
  let subtract := binary_sub' (const (encOut := N) 64) (snd encQuery N)
  let old := optionMapWithInput (f := fun (_ : Query) w => 64 - w) OverlapPeel.total_poly subtract
  exact otherwise_nat old pair_survival_poly

attribute [local irreducible] condition survival in
theorem conditional_charge_poly :
    ComputableInPolyTime (fun p : Base => conditionalCharge p.1.1 p.1.2 p.2) P O := by
  let T := encPair D encQuery
  let prepared := (fst D C).prod ((condition_poly.comp (fst D C)).prod (snd D C))
  let board := snd D encQuery
  let live := XORSAT.computableInPolyTime_solve.comp board.fst'
  let rest := survival_poly.comp board
  let mass := (weight_poly 3).comp (fst T N).fst'
  let multiply := binary_mul' mass (snd T N)
  let paid := optionMapWithInput (f := fun (p : (Equations × Row) × Query) w =>
    AffineClauseVolume.weight 3 p.1.1 p.1.2 * w) rest multiply
  exact ((live.ite paid (const (some 0))).comp prepared).of_enc_eq (fun _ => by
    rw [conditionalCharge]
    rfl)

attribute [local irreducible] OverlapPeel.charge conditionalCharge in
theorem charge_poly :
    ComputableInPolyTime (fun p : Base => charge p.1.1 p.1.2 p.2) P O := by
  let scale := binary_mul' (const (encOut := N) 8) (snd P N)
  let direct := optionMapWithInput (f := fun (_ : Base) w => 8*w) OverlapPeel.charge_poly scale
  exact otherwise_nat direct conditional_charge_poly

theorem total_poly : ComputableInPolyTime (totalWith charge) encQuery O :=
  total_with_poly charge_bound charge_poly

attribute [local irreducible] XORSAT.solve AffineClauseVolume.fits totalWith in
theorem solve_poly : ComputableInPolyTime solve encQuery (encOption B) := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let cut := binary_lt' (snd encQuery N) (const 512)
  let verdict := optionMapWithInput (f := fun (_ : Query) w => decide (w < 512)) total_poly cut
  exact live.ite (AffineClauseVolume.fits_poly.ite verdict (const none)) (const (some false))

attribute [local irreducible] solve OverlapPeel.solveCNF in
theorem solve_cnf_poly : ComputableInPolyTime solveCNF C (encOption B) :=
  (BinaryTorsoPath.Mixed.orElse_poly (solve_poly.comp ((const (encOut := G) []).prod id'))
    OverlapPeel.solve_cnf_poly).of_enc_eq (fun _ => by rw [solveCNF]; rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ConditionalMass
