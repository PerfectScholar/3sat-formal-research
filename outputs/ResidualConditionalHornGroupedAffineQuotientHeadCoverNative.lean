import ResidualConditionalHornGroupedAffineQuotientHeadCover
import ResidualConditionalHornGroupedAffineQuotientResidualNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor.HornBlock
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev E := XORSAT.encoding
private abbrev G := encPair R C
private abbrev Gs := encList G
private abbrev Q := encPair E (encPair C Gs)
private abbrev V := encPair R O
private abbrev Vs := encList V
private abbrev PairCNF := encPair C C

theorem selected_poly : ComputableInPolyTime selected C C := by
  let size := length_list L
  let tri := beq size (const (encOut := U) 3)
  have takeTwo : ComputableInPolyTime (fun r : Row => r.take 2) R R :=
    listTakeWithInput id' (const (encOut := U) 2)
  exact (AutarkyProfile.dedup_poly R).comp ((map takeTwo).comp (filter tri))

attribute [local irreducible] layouts full binary AffineCertificate.extract in
theorem agenda_poly : ComputableInPolyTime (fun p : Rows × Rows => agenda p.1 p.2) PairCNF Q := by
  let ctx := fst (encPair C (encPair C C)) R
  let f := ctx.fst'
  let ls := ctx.snd'.fst'
  let h := snd (encPair C (encPair C C)) R
  let data := f.prod (ls.prod h)
  let keys := (snd C (encPair C C)).snd'
  have groups : ComputableInPolyTime
      (fun p : Rows × Rows × Rows => p.2.2.map (fun h => (h,full p.1 p.2.1 h)))
      (encPair C (encPair C C)) Gs :=
    mapWithInput
      (f := fun (p : Rows × Rows × Rows) h => (h,full p.1 p.2.1 h))
      keys (h.prod (fullCofactor_poly.comp data))
  let src := fst C (encPair C C)
  let prepare := (AffineCertificate.extract_poly.comp src).prod
    ((binary_poly.comp src).prod groups)
  exact prepare.comp ((fst C C).prod ((cofactorLayouts_poly.comp (fst C C)).prod (snd C C)))

private theorem conclude_poly : ComputableInPolyTime conclude Vs O := by
  have yes : ComputableInPolyTime accepts V B :=
    beq (snd R O) (const (some true))
  have no : ComputableInPolyTime rejects V B :=
    beq (snd R O) (const (some false))
  let positive := anyWithInput (test := fun (_ : Votes) v => accepts v) id' (yes.comp (snd Vs V))
  let negative := allWithInput (test := fun (_ : Votes) v => rejects v) id' (no.comp (snd Vs V))
  exact positive.ite (const (some true)) (negative.ite (const (some false)) (const none))

attribute [local irreducible] binary conclude scanWith agenda in
theorem start_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (fun p : Rows × Rows => start ask p.1 p.2) PairCNF O := by
  let root := listAppend' (binary_poly.comp (fst C C)) (snd C C)
  let check := TwoSAT.computableInPolyTime_solve.comp root
  let branch := conclude_poly.comp ((scanWith_poly native).comp agenda_poly)
  exact check.ite (const (some true)) branch

attribute [local irreducible] start selected in
theorem attemptWith_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (attemptWith ask) C O :=
  (computableInPolyTime_all_length_le 3).ite
    ((start_poly native).comp (id'.prod selected_poly)) (const none)

attribute [local irreducible] attemptWith Residual.solveWith in
theorem solveWith_poly {ask : Rows → Option Bool} (native : ComputableInPolyTime ask C O) :
    ComputableInPolyTime (solveWith ask) C O :=
  orElse_poly (attemptWith_poly native) (Residual.solveWith_poly native)

theorem solve_poly : ComputableInPolyTime solve C O :=
  solveWith_poly Orientation.decideHorn_poly

theorem P_eq_NP_if_selected_covered {ask : Rows → Option Bool}
    (sound : Sound ask) (native : ComputableInPolyTime ask C O)
    (covers : ∀ f, WidthThree f → TwoSAT.solve (frame f) = false → BranchCoverage ask f)
    {InputType : Type} (enc : InputType ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider
    (fun f => (attemptWith ask f).getD false)
    (optionGetDWithInput (attemptWith_poly native) (const false)) _ enc
  intro f
  classical
  by_cases width : WidthThree f
  · have ready := attemptWith_total width (covers f width)
    cases result : attemptWith ask f with
    | none => simp [result] at ready
    | some b => simpa only [result,Option.getD_some] using attemptWith_exact sound result
  · have no : ¬ f.all (fun r => decide (r.length ≤ 3)) = true :=
      fun checked => width (fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr))
    have outside : f ∉ ThreeSAT := fun ofThree => width ofThree.1
    simp [attemptWith,no,outside]

theorem voteConclusion_poly : ComputableInPolyTime conclude Vs O :=
  conclude_poly

#print axioms selected_poly
#print axioms agenda_poly
#print axioms start_poly
#print axioms attemptWith_poly
#print axioms solveWith_poly
#print axioms solve_poly
#print axioms P_eq_NP_if_selected_covered

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover
