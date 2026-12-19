import ResidualHornSharedProductFactoredTransversalTriangleDualParityDecision
import ResidualHornSharedProductFactoredTransversalTriangleParityMassNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encSystem encEqn)
open AffineClauseVolume (Query encQuery)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState scopes_poly local_state_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev Q := encQuery
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev E := encEqn
private abbrev N := encNat
private abbrev B := encBool
private abbrev J := encIntBin
private abbrev V := encList N
private abbrev R := encRatio
private abbrev A := encOption R
private abbrev E₂ := encPair E E
private abbrev V₂ := encPair V V
private abbrev B₂ := encPair B B
private abbrev QE₂ := encPair Q E₂
private abbrev QV₂ := encPair Q V₂
private abbrev I := encPair E encUnary
private abbrev T := encPair (encPair (encPair N N) (encPair N N)) N
private abbrev O := encOption T
private abbrev Os := encList O

private theorem bindOption_poly {α β γ : Type} {I' : α ↪ List Bool} {X : β ↪ List Bool} {Y : γ ↪ List Bool}
    {head : α → Option β} {body : α × β → Option γ}
    (read : ComputableInPolyTime head I' (encOption X))
    (next : ComputableInPolyTime body (encPair I' X) (encOption Y)) :
    ComputableInPolyTime (fun p => (head p).bind (fun x => body (p,x))) I' (encOption Y) :=
  (optionElimWithInput (body := fun p x => body (p,x)) read (const (encOut := encOption Y) none) next).of_enc_eq
    (fun p => by cases head p <;> rfl)

private theorem board_cons_poly :
    ComputableInPolyTime (fun p : Query × (Eqn × Eqn) => p.2.1 :: p.2.2 :: p.1.1) QE₂ G := by
  let t := snd Q E₂
  exact cons' t.fst' (cons' t.snd' (fst Q E₂).fst')

attribute [local irreducible] relativeDenominator in
private theorem double_rank_poly :
    ComputableInPolyTime (fun p : Query × (Eqn × Eqn) => relativeDenominator p.1.1 [p.2.1,p.2.2]) QE₂ N := by
  let t := snd Q E₂
  let listed := cons' t.fst' (cons' t.snd' (const (encOut := G) []))
  exact relative_denominator_poly.comp ((fst Q E₂).fst'.prod listed)

attribute [local irreducible] rankedSurvival XORSAT.solve relativeDenominator in
theorem two_slice_fraction_poly :
    ComputableInPolyTime (fun p : Query × (Eqn × Eqn) => twoSliceFraction p.1 p.2.1 p.2.2) QE₂ A := by
  let slice := board_cons_poly.prod (fst Q E₂).snd'
  let yes := XORSAT.computableInPolyTime_solve.comp board_cons_poly
  let ratio := snd QE₂ R
  let scale := double_rank_poly.comp (fst QE₂ R)
  let adjust := ratio.fst'.prod (binary_mul' scale ratio.snd')
  let hit := optionMapWithInput (f := fun (p : Query × (Eqn × Eqn)) (r : Ratio) =>
    (r.1,relativeDenominator p.1.1 [p.2.1,p.2.2]*r.2)) (ranked_survival_poly.comp slice) adjust
  exact yes.ite hit (const (some (0,1)))

private abbrev RR := encPair R R
private abbrev RRRR := encPair RR RR

private theorem normalize_dual_poly :
    ComputableInPolyTime (fun p : Four Ratio => normalizeDual p.1.1 p.1.2 p.2.1 p.2.2) RRRR T := by
  let l := fst RR RR
  let r := snd RR RR
  let a := l.fst'
  let b := l.snd'
  let c := r.fst'
  let d := r.snd'
  let x := binary_mul' a.snd' b.snd'
  let y := binary_mul' c.snd' d.snd'
  let aa := binary_mul' (binary_mul' a.fst' b.snd') y
  let bb := binary_mul' (binary_mul' b.fst' a.snd') y
  let cc := binary_mul' (binary_mul' c.fst' d.snd') x
  let dd := binary_mul' (binary_mul' d.fst' c.snd') x
  exact ((aa.prod bb).prod (cc.prod dd)).prod (binary_mul' x y)

private theorem read_slice_poly (a b : Bool) :
    ComputableInPolyTime (fun p : Query × (Names × Names) => twoSliceFraction p.1 ⟨p.2.1,a⟩ ⟨p.2.2,b⟩)
      QV₂ A := by
  let vs := snd Q V₂
  let row₁ := encAffineEquation_mk_polyTime N vs.fst' (const (encOut := B) a)
  let row₂ := encAffineEquation_mk_polyTime N vs.snd' (const (encOut := B) b)
  exact two_slice_fraction_poly.comp ((fst Q V₂).prod (row₁.prod row₂))

attribute [local irreducible] twoSliceFraction normalizeDual in
theorem dual_phase_profile_poly :
    ComputableInPolyTime (fun p : Query × (Names × Names) => dualPhaseProfile p.1 p.2.1 p.2.2) QV₂ O := by
  let P₁ := encPair QV₂ R
  let P₂ := encPair P₁ R
  let P₃ := encPair P₂ R
  let h₁ := fst QV₂ R
  let h₂ := fst P₁ R
  let h₃ := fst P₂ R
  let h₄ := fst P₃ R
  let d := snd P₃ R
  let abc := h₄.fst'
  let a := abc.fst'.snd'
  let b := abc.snd'
  let c := h₄.snd'
  let normalize := normalize_dual_poly.comp ((a.prod b).prod (c.prod d))
  let last := optionMapWithInput
    (f := fun (p : (((Query × (Names × Names)) × Ratio) × Ratio) × Ratio) d =>
      normalizeDual p.1.1.2 p.1.2 p.2 d)
    ((read_slice_poly true true).comp h₃.fst'.fst') normalize
  exact bindOption_poly (read_slice_poly false false)
    (bindOption_poly ((read_slice_poly false true).comp h₁)
      (bindOption_poly ((read_slice_poly true false).comp h₂.fst') last))

private theorem dual_filter_names_poly :
    ComputableInPolyTime (fun p : Names × Names => p.2.filter p.1.contains) (encPair V V) V := by
  let arg := fst (encPair V V) N
  exact filterWithInput (test := fun (p : Names × Names) v => p.1.contains v) (snd V V)
    (contains arg.fst' (snd (encPair V V) N))

theorem dual_profiles_poly :
    ComputableInPolyTime (fun p : Query × (Names × Names) => dualParityProfiles p.1 p.2.1 p.2.2) QV₂ Os := by
  let arg := fst QV₂ V
  let ns := snd QV₂ V
  let localQ := local_state_poly.comp (arg.fst'.prod ns)
  let u := dual_filter_names_poly.comp (ns.prod arg.snd'.fst')
  let v := dual_filter_names_poly.comp (ns.prod arg.snd'.snd')
  exact mapWithInput (f := fun (p : Query × (Names × Names)) ns => dualPhaseProfile (localState p.1 ns)
    (p.2.1.filter ns.contains) (p.2.2.filter ns.contains))
    (scopes_poly.comp (fst Q V₂)) (dual_phase_profile_poly.comp (localQ.prod (u.prod v)))

private theorem dual_parity_sign_poly : ComputableInPolyTime paritySign B J :=
  id'.ite (const (-1)) (const 1)

private theorem dual_weight_poly :
    ComputableInPolyTime (fun p : (Bool × Bool) × DualProfile => dualWeight p.2 p.1.1 p.1.2)
      (encPair B₂ T) J := by
  let z := (snd B₂ T).fst'
  let k := fst B₂ T
  let a := dual_parity_sign_poly.comp k.fst'
  let b := dual_parity_sign_poly.comp k.snd'
  let x₀ := intBin_natCast.comp z.fst'.fst'
  let x₁ := intBin_mul' b (intBin_natCast.comp z.fst'.snd')
  let x₂ := intBin_mul' a (intBin_natCast.comp z.snd'.fst')
  let x₃ := intBin_mul' (intBin_mul' a b) (intBin_natCast.comp z.snd'.snd')
  exact intBin_add' (intBin_add' (intBin_add' x₀ x₁) x₂) x₃

private theorem dual_product_poly (a b : Bool) :
    ComputableInPolyTime (fun ps => dualMomentProduct ps a b) (encList T) J := by
  exact intBin_prod.comp (map (dual_weight_poly.comp
    ((const (encOut := B₂) (a,b)).prod (id' (encIn := T)))))

attribute [local irreducible] dualMomentProduct in
theorem dual_blend_poly :
    ComputableInPolyTime (fun p : (Bool × Bool) × List DualProfile => dualBlend p.1.1 p.1.2 p.2)
      (encPair B₂ (encList T)) R := by
  let ps := snd B₂ (encList T)
  let bits := fst B₂ (encList T)
  let a := dual_parity_sign_poly.comp bits.fst'
  let b := dual_parity_sign_poly.comp bits.snd'
  let x₀ := (dual_product_poly false false).comp ps
  let x₁ := intBin_mul' a ((dual_product_poly true false).comp ps)
  let x₂ := intBin_mul' b ((dual_product_poly false true).comp ps)
  let x₃ := intBin_mul' (intBin_mul' a b) ((dual_product_poly true true).comp ps)
  let num := intBin_natAbs.comp (intBin_add' (intBin_add' (intBin_add' x₀ x₁) x₂) x₃)
  let den := binary_prod.comp (map (snd (encPair (encPair N N) (encPair N N)) N))
  exact num.prod (binary_mul' (const (encOut := N) 4) (den.comp ps))

attribute [local irreducible] dualParityProfiles dualBlend XORSAT.solve in
theorem dual_parity_blend_poly :
    ComputableInPolyTime (fun p : Query × (Eqn × Eqn) => dualParityBlend p.1 p.2.1 p.2.2) QE₂ A := by
  let q := fst Q E₂
  let rs := snd Q E₂
  let n₁ := encAffineEquation_vars_polyTime N rs.fst'
  let n₂ := encAffineEquation_vars_polyTime N rs.snd'
  let b₁ := encAffineEquation_rhs_polyTime N rs.fst'
  let b₂ := encAffineEquation_rhs_polyTime N rs.snd'
  let profiles := dual_profiles_poly.comp (q.prod (n₁.prod n₂))
  let data := encPair B₂ Os
  let verdicts := snd B₂ Os
  let all := allWithInput (test := fun (_ : (Bool × Bool) × List (Option DualProfile)) v => v.isSome)
    verdicts (optionIsSome (snd data O))
  let values := map (optionGetDWithInput (id' (encIn := O)) (const (encOut := T) emptyDualProfile))
  let combine := (optionSome R).comp (dual_blend_poly.comp ((fst B₂ Os).prod (values.comp verdicts)))
  let calculated := (all.ite combine (const none)).comp ((b₁.prod b₂).prod profiles)
  let empty := contains q.snd' (const (encOut := BatchBinary.encRow) [])
  exact (XORSAT.computableInPolyTime_solve.comp q.fst').ite
    (empty.ite (const (some (0,1))) calculated) (const none)

private theorem dual_marker_poly : ComputableInPolyTime marker N E := by
  let double := cons' id' (cons' (id' (encIn := N)) (const []))
  exact encAffineEquation_mk_polyTime N double (const (encOut := B) false)

private theorem dual_padded_poly : ComputableInPolyTime (fun p : Query × Names => padded p.1 p.2)
    (encPair Q V) Q := by
  let q := fst Q V
  exact (listAppend' q.fst' ((map dual_marker_poly).comp (snd Q V))).prod q.snd'

attribute [local irreducible] dualParityBlend XORSAT.solve relativeDenominator in
theorem dual_parity_on_poly :
    ComputableInPolyTime (fun p : Query × (Eqn × Eqn) => dualParityOn p.1 p.2.1 p.2.2) QE₂ A := by
  let e := snd Q E₂
  let names := listAppend' (encAffineEquation_vars_polyTime N e.fst') (encAffineEquation_vars_polyTime N e.snd')
  let prepared := (dual_padded_poly.comp ((fst Q E₂).prod names)).prod e
  let estimate := dual_parity_blend_poly.comp prepared
  let ratio := snd QE₂ R
  let scale := double_rank_poly.comp (fst QE₂ R)
  let adjust := (binary_mul' ratio.fst' scale).prod ratio.snd'
  let hit := optionMapWithInput (f := fun (p : Query × (Eqn × Eqn)) (r : Ratio) =>
    (r.1*relativeDenominator p.1.1 [p.2.1,p.2.2],r.2)) estimate adjust
  exact (XORSAT.computableInPolyTime_solve.comp board_cons_poly).ite hit (const (some (0,1)))

private theorem erase_board_poly :
    ComputableInPolyTime (fun p : Query × (Eqn × Nat) => (p.1.1.eraseIdx p.2.2,p.1.2))
      (encPair Q I) Q := by
  let q := fst Q I
  let picked := snd Q I
  let front := listTakeWithInput q.fst' picked.snd'
  let tail := listDropWithInput q.fst' (unary_succ.comp picked.snd')
  let rest := (listAppend' front tail).of_enc_eq (g := fun p : Query × (Eqn × Nat) =>
    p.1.1.eraseIdx p.2.2) (fun _ => by rw [List.eraseIdx_eq_take_drop_succ]; rfl)
  exact rest.prod q.snd'

private theorem dual_second_poly :
    ComputableInPolyTime (fun p : Query × Eqn => dualSecond p.1 p.2) (encPair Q E) A := by
  let P := encPair Q E
  let p := fst P I
  let pick := snd P I
  let reduced := erase_board_poly.comp (p.fst'.prod pick)
  let tryPair := dual_parity_on_poly.comp (reduced.prod (p.snd'.prod pick.fst'))
  exact findSome_poly (offer := fun (p : Query × Eqn) chosen => dualSecondOffer p.1 p.2 chosen)
    ((zipIdx E).comp (fst Q E).fst') tryPair

theorem dual_parity_survival_poly : ComputableInPolyTime dualParitySurvival Q A :=
  findSome_poly (offer := dualFirstOffer) ((zipIdx E).comp (fst G C))
    (dual_second_poly.comp (erase_board_poly.prod (snd Q I).fst'))

attribute [local irreducible] dualParitySurvival parityMeasure in
theorem dual_parity_measure_poly : ComputableInPolyTime dualParityMeasure Q A := by
  let keep := (optionSome R).comp (snd Q R)
  exact (optionElimWithInput (body := fun (_ : Query) r => some r) dual_parity_survival_poly
    parity_measure_poly keep).of_enc_eq (fun q => by unfold dualParityMeasure; cases dualParitySurvival q <;> rfl)

theorem solve_dual_parity_poly : ComputableInPolyTime solveDualParity Q (encOption B) :=
  solve_with_poly dual_parity_measure_poly

def solveDualParityCNF (f : CNF Nat) : Option Bool :=
  (solveDualParity (paritySource f)).orElse fun _ => solveParityCNF f

theorem solve_dual_parity_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveDualParityCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases trial : solveDualParity (paritySource f) with
  | none => exact solve_parity_cnf_exact (by simpa [solveDualParityCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solveDualParityCNF,trial] using hit
    subst out
    exact (solve_dual_parity_exact trial).trans (parity_source_sat f)

attribute [local irreducible] solveWith paritySource solveParityCNF in
theorem solve_dual_parity_cnf_poly : ComputableInPolyTime solveDualParityCNF C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_dual_parity_poly.comp parity_source_poly) solve_parity_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
