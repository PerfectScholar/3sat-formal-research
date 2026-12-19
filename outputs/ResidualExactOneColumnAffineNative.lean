import ResidualExactOneColumnAffine

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open AffineRows (encEqn encSystem)
open SemanticPivotFactor
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource

set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev G := encSystem
private abbrev Q := encPair G C
private abbrev NN := encPair N N
private abbrev O := encOption B

private theorem names_poly : ComputableInPolyTime (fun r : Clause Nat => r.map Prod.fst) R (encList N) :=
  map (fst N B)

private theorem hits_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => hits p.1 p.2)
    (encPair R N) B :=
  contains (names_poly.comp (fst R N)) (snd R N)

private theorem same_poly : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => same p.1 p.2.1 p.2.2)
    (encPair C NN) B := by
  let inp := encPair C NN
  let row := snd inp R
  let names := (fst inp R).snd'
  exact allWithInput (fst C NN)
    (beq (hits_poly.comp (row.prod names.fst')) (hits_poly.comp (row.prod names.snd')))

private theorem keep_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => keep p.1 p.2)
    (encPair C N) B := by
  let inp := encPair C N
  let ctx := fst inp N
  let w := snd inp N
  let v := ctx.snd'
  have menu := (CNF.computableInPolyTime_distinctVars N).comp (fst C N)
  let eq := same_poly.comp (ctx.fst'.prod (v.prod w))
  exact bool_not.comp (anyWithInput menu (bool_and' (binary_lt' w v) eq))

private theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => trim p.1 p.2)
    (encPair C R) R := by
  let inp := encPair C R
  exact filterWithInput (snd C R)
    (keep_poly.comp ((fst inp L).fst'.prod (snd inp L).fst'))

theorem quotient_poly : ComputableInPolyTime quotient C C :=
  mapWithInput (f := trim) id' trim_poly

private theorem parity_poly : ComputableInPolyTime parity R encEqn :=
  encAffineEquation_mk_polyTime N names_poly (const true)

private theorem denyAll_poly : ComputableInPolyTime denyAll R R :=
  map ((fst N B).prod (const false))

private theorem ternary_poly : ComputableInPolyTime isTernary R B :=
  beq (length_list L) (const (encOut := encUnary) 3)

theorem mixed_poly : ComputableInPolyTime mixed C Q :=
  (map parity_poly).prod ((map denyAll_poly).comp (filter ternary_poly))

theorem individuallyLive_poly : ComputableInPolyTime individuallyLive Q B :=
  allWithInput (snd G C) AffineCollectiveFusion.decideTarget_poly

attribute [local irreducible] individuallyLive XORSAT.solve
  AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve in
theorem judgeQuery_poly : ComputableInPolyTime judgeQuery Q O := by
  have empty := (listIsEmpty' R).comp (snd G C)
  have parityCheck := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let joint := AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.solve_poly
  exact empty.ite ((optionSome B).comp parityCheck) (individuallyLive_poly.ite joint (const (some false)))

attribute [local irreducible] quotient mixed judgeQuery in
theorem judge_poly : ComputableInPolyTime judge C O :=
  judgeQuery_poly.comp (mixed_poly.comp quotient_poly)

attribute [local irreducible] judge ComponentReadout.solve fromPositive in
theorem compactSolve_poly : ComputableInPolyTime compactSolve C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) judge_poly
    (ComponentReadout.solve_poly.comp fromPositive_poly) ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  cases result : judge f <;> simp [compactSolve,result]

attribute [local irreducible] recoverPositive compactSolve in
theorem solveRecovered_poly : ComputableInPolyTime solveRecovered C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) p => compactSolve p)
    recoverPositive_poly (const none) (compactSolve_poly.comp (snd C C))).of_enc_eq
  intro f
  cases decoded : recoverPositive f <;> simp [solveRecovered,decoded]

attribute [local irreducible] solveRecovered solveJoint in
theorem solve_poly : ComputableInPolyTime solve C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    solveRecovered_poly solveJoint_poly ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  cases result : solveRecovered f <;> simp [solve,result]

attribute [local irreducible] solve compactSolve HardImage.image toPositiveOneInExactThreeSATThree in
theorem P_eq_NP_of_coverage
    (covered : ∀ f, ∃ b, compactSolve (toPositiveOneInExactThreeSATThree f) = some b)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let answer (f : CNF Nat) := (solve f).getD false
  have time : ComputableInPolyTime answer C B := optionGetDWithInput solve_poly (const false)
  refine HardImage.P_eq_NP_of_image_solver answer time (fun f => ?_) enc
  obtain ⟨b,ready⟩ := covered f
  have hit : solve (HardImage.image f) = some b := (solve_image f).trans ready
  have width : ∀ r ∈ HardImage.image f,r.length ≤ 3 :=
    fun r hr => ((HardImage.image_shape f).1.1 r hr).1.le
  have agrees : b = true ↔ HardImage.image f ∈ ThreeSAT := solve_exact width hit
  have narrow : HardImage.image f ∈ ThreeSAT ↔ (HardImage.image f).Satisfiable := and_iff_right width
  simpa [answer,hit] using agrees.trans narrow

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ColumnQuotient
