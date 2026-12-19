import ResidualHornSharedProductFactoredTransversalTriangleParityDecision
import ResidualHornSharedProductFactoredTransversalTriangleRankedMassNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encSystem encEqn)
open AffineClauseVolume (Query encQuery)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState scopes_poly local_state_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

private abbrev Q := encQuery
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev N := encNat
private abbrev B := encBool
private abbrev J := encIntBin
private abbrev V := encList N
private abbrev A := encOption encRatio
private abbrev T := encPair (encPair N N) N
private abbrev O := encOption T
private abbrev Os := encList O
private abbrev QE := encPair Q E

private theorem eqn_cons_poly :
    ComputableInPolyTime (fun p : Query × Eqn => p.2 :: p.1.1) QE G :=
  cons' (snd Q E) (fst Q E).fst'

attribute [local irreducible] relativeDenominator in
private theorem single_rank_poly :
    ComputableInPolyTime (fun p : Query × Eqn => relativeDenominator p.1.1 [p.2]) QE N :=
  relative_denominator_poly.comp ((fst Q E).fst'.prod (cons' (snd Q E) (const (encOut := G) [])))

attribute [local irreducible] rankedSurvival XORSAT.solve relativeDenominator in
theorem slice_fraction_poly :
    ComputableInPolyTime (fun p : Query × Eqn => sliceFraction p.1 p.2) QE A := by
  let onSlice := eqn_cons_poly.prod (fst Q E).snd'
  let yes := XORSAT.computableInPolyTime_solve.comp eqn_cons_poly
  let ratio := snd QE encRatio
  let scale := single_rank_poly.comp (fst QE encRatio)
  let adjust := ratio.fst'.prod (binary_mul' scale ratio.snd')
  let hit := optionMapWithInput (f := fun (p : Query × Eqn) (r : Ratio) =>
    (r.1,relativeDenominator p.1.1 [p.2]*r.2)) (ranked_survival_poly.comp onSlice) adjust
  exact yes.ite hit (const (some (0,1)))

private theorem normalize_profile_poly :
    ComputableInPolyTime (fun p : Ratio × Ratio => normalizeProfile p.1 p.2)
      (encPair encRatio encRatio) T := by
  let even := fst encRatio encRatio
  let odd := snd encRatio encRatio
  exact ((binary_mul' even.fst' odd.snd').prod (binary_mul' odd.fst' even.snd')).prod
    (binary_mul' even.snd' odd.snd')

attribute [local irreducible] sliceFraction normalizeProfile in
theorem phase_profile_poly :
    ComputableInPolyTime (fun p : Query × Names => phaseProfile p.1 p.2) (encPair Q V) O := by
  let P := encPair Q V
  let q := fst Q V
  let names := snd Q V
  let even : ComputableInPolyTime (fun p : Query × Names => sliceFraction p.1 ⟨p.2,false⟩) P A :=
    slice_fraction_poly.comp (q.prod (encAffineEquation_mk_polyTime N names (const (encOut := B) false)))
  let odd : ComputableInPolyTime (fun p : Query × Names => sliceFraction p.1 ⟨p.2,true⟩) P A :=
    slice_fraction_poly.comp (q.prod (encAffineEquation_mk_polyTime N names (const (encOut := B) true)))
  let old := fst P encRatio
  let one := optionMapWithInput (f := fun (p : (Query × Names) × Ratio) r => normalizeProfile p.2 r)
    (odd.comp old) (normalize_profile_poly.comp ((fst (encPair P encRatio) encRatio).snd'.prod
      (snd (encPair P encRatio) encRatio)))
  exact (optionElimWithInput (body := fun (p : Query × Names) (r : Ratio) =>
    (sliceFraction p.1 ⟨p.2,true⟩).map (normalizeProfile r))
    even (const (encOut := O) none) one).of_enc_eq (fun p => by
      unfold phaseProfile
      cases sliceFraction p.1 ⟨p.2,false⟩ <;> rfl)

private theorem filter_names_poly :
    ComputableInPolyTime (fun p : Names × Names => p.2.filter p.1.contains) (encPair V V) V := by
  let arg := fst (encPair V V) N
  exact filterWithInput (test := fun (p : Names × Names) v => p.1.contains v) (snd V V)
    (contains arg.fst' (snd (encPair V V) N))

theorem parity_profiles_poly :
    ComputableInPolyTime (fun p : Query × Names => parityProfiles p.1 p.2) (encPair Q V) Os := by
  let P := encPair Q V
  let arg := fst P V
  let ns := snd P V
  let localQ := local_state_poly.comp (arg.fst'.prod ns)
  let filter := filter_names_poly.comp (ns.prod arg.snd')
  exact mapWithInput (f := fun (p : Query × Names) ns =>
    phaseProfile (localState p.1 ns) (p.2.filter ns.contains)) (scopes_poly.comp (fst Q V))
    (phase_profile_poly.comp (localQ.prod filter))

private theorem profile_total_poly : ComputableInPolyTime profileTotal T J := by
  let bins := fst (encPair N N) N
  exact intBin_add' (intBin_natCast.comp bins.fst') (intBin_natCast.comp bins.snd')

private theorem profile_signed_poly : ComputableInPolyTime profileSigned T J := by
  let bins := fst (encPair N N) N
  exact intBin_sub' (intBin_natCast.comp bins.fst') (intBin_natCast.comp bins.snd')

private theorem parity_sign_poly : ComputableInPolyTime paritySign B J :=
  id'.ite (const (-1)) (const 1)

theorem blend_poly : ComputableInPolyTime (fun p : Bool × List ParityProfile => blend p.1 p.2)
    (encPair B (encList T)) encRatio := by
  let ps := snd B (encList T)
  let total := intBin_prod.comp (map profile_total_poly)
  let signed := intBin_prod.comp (map profile_signed_poly)
  let sign := parity_sign_poly.comp (fst B (encList T))
  let num := intBin_natAbs.comp (intBin_add' (total.comp ps) (intBin_mul' sign (signed.comp ps)))
  let den := binary_prod.comp (map (snd (encPair N N) N))
  exact num.prod (binary_mul' (const (encOut := N) 2) (den.comp ps))

attribute [local irreducible] parityProfiles blend XORSAT.solve in
theorem parity_blend_poly :
    ComputableInPolyTime (fun p : Query × Eqn => parityBlend p.1 p.2) QE A := by
  let q := fst Q E
  let row := snd Q E
  let names := encAffineEquation_vars_polyTime N row
  let rhs := encAffineEquation_rhs_polyTime N row
  let profiles := parity_profiles_poly.comp (q.prod names)
  let data := encPair B Os
  let verdicts := snd B Os
  let all := allWithInput (test := fun (_ : Bool × List (Option ParityProfile)) v => v.isSome)
    verdicts (optionIsSome (snd data O))
  let values := map (optionGetDWithInput (id' (encIn := O)) (const (encOut := T) ((0,0),1)))
  let combine := (optionSome encRatio).comp (blend_poly.comp ((fst B Os).prod (values.comp verdicts)))
  let calculated := (all.ite combine (const none)).comp (rhs.prod profiles)
  let empty := contains q.snd' (const (encOut := BatchBinary.encRow) [])
  exact (XORSAT.computableInPolyTime_solve.comp q.fst').ite
    (empty.ite (const (some (0,1))) calculated) (const none)

private theorem marker_poly : ComputableInPolyTime marker N E := by
  let double := cons' id' (cons' (id' (encIn := N)) (const []))
  exact encAffineEquation_mk_polyTime N double (const (encOut := B) false)

private theorem padded_poly : ComputableInPolyTime (fun p : Query × Names => padded p.1 p.2)
    (encPair Q V) Q := by
  let q := fst Q V
  exact (listAppend' q.fst' ((map marker_poly).comp (snd Q V))).prod q.snd'

attribute [local irreducible] parityBlend XORSAT.solve relativeDenominator in
theorem parity_on_poly :
    ComputableInPolyTime (fun p : Query × Eqn => parityOn p.1 p.2) QE A := by
  let e := snd Q E
  let prepared := (padded_poly.comp ((fst Q E).prod (encAffineEquation_vars_polyTime N e))).prod e
  let estimate := parity_blend_poly.comp prepared
  let ratio := snd QE encRatio
  let scale := single_rank_poly.comp (fst QE encRatio)
  let adjust := (binary_mul' ratio.fst' scale).prod ratio.snd'
  let hit := optionMapWithInput (f := fun (p : Query × Eqn) (r : Ratio) =>
    (r.1*relativeDenominator p.1.1 [p.2],r.2)) estimate adjust
  exact (XORSAT.computableInPolyTime_solve.comp eqn_cons_poly).ite hit (const (some (0,1)))

private theorem parity_offer_poly :
    ComputableInPolyTime (fun p : Query × (Eqn × Nat) => parityOffer p.1 p.2)
      (encPair Q (encPair E encUnary)) A := by
  let I := encPair E encUnary
  let q := fst Q I
  let picked := snd Q I
  let front := listTakeWithInput q.fst' picked.snd'
  let tail := listDropWithInput q.fst' (unary_succ.comp picked.snd')
  let rest := (listAppend' front tail).of_enc_eq (g := fun p : Query × (Eqn × Nat) =>
    p.1.1.eraseIdx p.2.2) (fun _ => by rw [List.eraseIdx_eq_take_drop_succ]; rfl)
  exact parity_on_poly.comp ((rest.prod q.snd').prod picked.fst')

theorem parity_survival_poly : ComputableInPolyTime paritySurvival Q A :=
  findSome_poly (offer := parityOffer) ((zipIdx E).comp (fst G C)) parity_offer_poly

attribute [local irreducible] paritySurvival rankedSurvival in
theorem parity_measure_poly : ComputableInPolyTime parityMeasure Q A := by
  let keep := (optionSome encRatio).comp (snd Q encRatio)
  exact (optionElimWithInput (body := fun (_ : Query) r => some r) parity_survival_poly
    ranked_survival_poly keep).of_enc_eq (fun q => by unfold parityMeasure; cases paritySurvival q <;> rfl)

theorem solve_parity_poly : ComputableInPolyTime solveParity Q (encOption B) :=
  solve_with_poly parity_measure_poly

theorem parity_source_poly : ComputableInPolyTime paritySource C Q :=
  AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := V) []))

def solveParityCNF (f : CNF Nat) : Option Bool :=
  (solveParity (paritySource f)).orElse fun _ => solveRankedCNF f

theorem solve_parity_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveParityCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases trial : solveParity (paritySource f) with
  | none => exact solve_ranked_cnf_exact (by simpa [solveParityCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solveParityCNF,trial] using hit
    subst out
    exact (solve_parity_exact trial).trans (parity_source_sat f)

attribute [local irreducible] solveWith paritySource solveRankedCNF in
theorem solve_parity_cnf_poly : ComputableInPolyTime solveParityCNF C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_parity_poly.comp parity_source_poly) solve_ranked_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
