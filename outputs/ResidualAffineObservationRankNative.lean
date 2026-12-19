import ResidualAffineObservationRank
import ResidualExactOneColumnAffineNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)
open AffineClauseLearning (pin_poly)
open AffineClauseVolume (Query)
open SameScopeTrim (value_poly)

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev W := encList B
private abbrev Q := encPair G C
private abbrev R := encPair B W
private abbrev Payload := encPair K W
private abbrev Task := encPair Q Payload
private abbrev Side := encPair Q K
private abbrev O := encOption B

private theorem homogeneous_poly : ComputableInPolyTime homogeneous G G := by
  have names : ComputableInPolyTime (fun e : AffineRows.Eqn => e.vars) E K := by fun_prop
  exact map (encAffineEquation_mk_polyTime N names (const false))

private theorem constantUnits_poly (b : Bool) :
    ComputableInPolyTime (fun ns => units ns b) K G :=
  map (pin_poly.comp (id'.prod (const b)))

private theorem visibleNames_poly :
    ComputableInPolyTime (fun q : Query => q.2.distinctVars) Q K :=
  (CNF.computableInPolyTime_distinctVars N).comp (snd G C)

theorem coordinates_poly : ComputableInPolyTime coordinates Q K := by
  have names : ComputableInPolyTime (fun e : AffineRows.Eqn => e.vars) E K := by fun_prop
  have head := listHeadDWithInput names (const 0)
  let base := homogeneous_poly.comp (fst G C)
  let probes := (constantUnits_poly false).comp visibleNames_poly
  exact (map head).comp (AffineRelativeBasis.select_poly.comp (base.prod probes))

private theorem phasePins_poly :
    ComputableInPolyTime (fun p : List Nat × List Bool => phasePins p.1 p.2) Payload G :=
  (map pin_poly).comp (ComputableInPolyTime.zip N B)

private theorem phaseReport_poly :
    ComputableInPolyTime (fun p : Query × (List Nat × List Bool) => phaseReport p.1 p.2.1 p.2.2) Task R := by
  let raw := fst Q Payload
  let pins := phasePins_poly.comp (snd Q Payload)
  let base := listAppend' pins raw.fst'
  let probes := (constantUnits_poly true).comp (visibleNames_poly.comp raw)
  exact AffineSharedElimination.run_poly.comp (base.prod probes)

private theorem evaluateReport_poly : ComputableInPolyTime
    (fun p : Query × (Bool × List Bool) => p.2.1 && p.1.2.eval (SameScopeTrim.value p.1.2.distinctVars p.2.2))
    (encPair Q R) B := by
  let inp := encPair Q R
  let cnf := (fst Q R).snd'
  let reply := snd Q R
  let data := (visibleNames_poly.comp (fst Q R)).prod reply.snd'
  let read := value_poly.comp ((data.comp (fst inp N)).prod (snd inp N))
  have evaluated := CNF.computableInPolyTime_eval (encV := N)
    (σ := fun p : Query × (Bool × List Bool) => SameScopeTrim.value p.1.2.distinctVars p.2.2) cnf read
  exact bool_and' reply.fst' evaluated

attribute [local irreducible] phaseReport in
theorem phaseAccepts_poly :
    ComputableInPolyTime (fun p : Query × (List Nat × List Bool) => phaseAccepts p.1 p.2.1 p.2.2) Task B :=
  evaluateReport_poly.comp ((fst Q Payload).prod phaseReport_poly)

attribute [local irreducible] phaseAccepts ClosedComponentSqueeze.assignments in
theorem onCoordinates_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => onCoordinates cap p.1 p.2) Side O := by
  let chosen := snd Q K
  let wordList := (ClosedComponentSqueeze.assignments_poly cap).comp chosen
  let ctx := fst Side W
  let arg := ctx.fst'.prod (ctx.snd'.prod (snd Side W))
  let scan := anyWithInput (test := fun (p : Query × List Nat) w => phaseAccepts p.1 p.2 w)
    wordList (phaseAccepts_poly.comp arg)
  let fits := unary_le' ((length_list N).comp chosen) (const (encOut := encUnary) cap)
  exact (fits.ite ((optionSome B).comp scan) (const none)).of_enc_eq (fun _ => by
    simp only [onCoordinates,decide_eq_true_eq,Function.comp_apply])

attribute [local irreducible] coordinates onCoordinates in
theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q O :=
  (onCoordinates_poly cap).comp (id'.prod coordinates_poly)

end CanonicalResidual.PhaseJoin.AffineObservationRank

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationRank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open ColumnQuotient (Positive Distinct quotient mixed)
open SemanticPivotFactor

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

def quick (cap : Nat) (p : CNF Nat) : Option Bool := AffineObservationRank.solve cap (mixed (quotient p))

theorem quick_exact {cap : Nat} {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) (hit : quick cap p = some b) :
    b = true ↔ p.OneSatisfiable := by
  have shape := (PositiveOneInExactThreeSATThree.syntaxCheck_iff p).mp valid
  have pos : Positive p := (OneSAT.positiveCheck_iff p).mp shape.2.1
  have nd : Distinct p := fun r hr => (shape.1 r hr).2
  have width : ∀ r ∈ p,r.length ≤ 3 := fun r hr => (shape.1 r hr).1.le
  exact (AffineObservationRank.solve_exact hit).trans
    ((ColumnQuotient.mixed_sat (ColumnQuotient.quotient_positive pos) (ColumnQuotient.quotient_width width)).trans
      (ColumnQuotient.quotient_sat pos nd))

def compactSolve (cap : Nat) (p : CNF Nat) : Option Bool :=
  (quick cap p).orElse (fun _ => ColumnQuotient.compactSolve p)

theorem compactSolve_exact {cap : Nat} {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) (hit : compactSolve cap p = some b) :
    b = true ↔ p.OneSatisfiable := by
  cases tryRank : quick cap p with
  | none => exact ColumnQuotient.compactSolve_exact valid (by simpa [compactSolve,tryRank] using hit)
  | some v =>
    have eq : v = b := by simpa [compactSolve,tryRank] using hit
    subst v
    exact quick_exact valid tryRank

def solveRecovered (cap : Nat) (f : CNF Nat) : Option Bool := (recoverPositive f).bind (compactSolve cap)

theorem solveRecovered_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : solveRecovered cap f = some b) : b = true ↔ f.Satisfiable := by
  cases decoded : recoverPositive f with
  | none => simp [solveRecovered,decoded] at got
  | some p =>
    exact (compactSolve_exact (recover_shape decoded) (by simpa [solveRecovered,decoded] using got)).trans
      (recover_sat decoded).symm

def solve (cap : Nat) (f : CNF Nat) : Option Bool :=
  (solveRecovered cap f).orElse (fun _ => solveJoint f)

theorem solve_exact {cap : Nat} {f : CNF Nat} {b : Bool} (width : ∀ r ∈ f,r.length ≤ 3)
    (hit : solve cap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases h : solveRecovered cap f with
  | none => exact solveJoint_exact (by simpa [solve,h] using hit)
  | some v =>
    have eq : v = b := by simpa [solve,h] using hit
    subst v
    exact (solveRecovered_exact h).trans (and_iff_right width).symm

attribute [local irreducible] toPositiveOneInExactThreeSATThree HardImage.image compactSolve in
theorem solve_image (cap : Nat) (f : CNF Nat) :
    solve cap (HardImage.image f) = compactSolve cap (toPositiveOneInExactThreeSATThree f) := by
  unfold solve solveRecovered
  rw [recover_image,HardImage.image_declines]
  cases got : compactSolve cap (toPositiveOneInExactThreeSATThree f) <;> simp [got]

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

theorem quick_poly (cap : Nat) : ComputableInPolyTime (quick cap) C O :=
  (AffineObservationRank.solve_poly cap).comp (ColumnQuotient.mixed_poly.comp ColumnQuotient.quotient_poly)

attribute [local irreducible] quick ColumnQuotient.compactSolve in
theorem compactSolve_poly (cap : Nat) : ComputableInPolyTime (compactSolve cap) C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (quick_poly cap)
    ColumnQuotient.compactSolve_poly ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  cases got : quick cap f <;> simp [compactSolve,got]

attribute [local irreducible] recoverPositive compactSolve in
theorem solveRecovered_poly (cap : Nat) : ComputableInPolyTime (solveRecovered cap) C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) p => compactSolve cap p)
    recoverPositive_poly (const none) ((compactSolve_poly cap).comp (snd C C))).of_enc_eq
  intro f
  cases got : recoverPositive f <;> simp [solveRecovered,got]

attribute [local irreducible] solveRecovered solveJoint in
theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (solveRecovered_poly cap) solveJoint_poly ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  cases got : solveRecovered cap f <;> simp [solve,got]

attribute [local irreducible] solve compactSolve HardImage.image toPositiveOneInExactThreeSATThree in
theorem P_eq_NP_of_coverage {cap : Nat}
    (covered : ∀ f, ∃ b, compactSolve cap (toPositiveOneInExactThreeSATThree f) = some b)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let answer (f : CNF Nat) := (solve cap f).getD false
  have time : ComputableInPolyTime answer C B := optionGetDWithInput (solve_poly cap) (const false)
  refine HardImage.P_eq_NP_of_image_solver answer time (fun f => ?_) enc
  obtain ⟨b,ready⟩ := covered f
  have hit : solve cap (HardImage.image f) = some b := (solve_image cap f).trans ready
  have width : ∀ r ∈ HardImage.image f,r.length ≤ 3 :=
    fun r hr => ((HardImage.image_shape f).1.1 r hr).1.le
  have agrees : b = true ↔ HardImage.image f ∈ ThreeSAT := solve_exact width hit
  have narrow : HardImage.image f ∈ ThreeSAT ↔ (HardImage.image f).Satisfiable := and_iff_right width
  simpa [answer,hit] using agrees.trans narrow

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationRank
