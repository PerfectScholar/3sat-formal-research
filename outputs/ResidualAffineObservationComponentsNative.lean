import ResidualAffineObservationComponents
import ResidualAffineObservationRankNative
import ResidualAffinePhaseMaskJointFactorsNative
import ResidualAffineDisjointCoverNative
import ResidualAffineClauseBatchNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encEqn encSystem)
open AffineClauseVolume (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev Q := encPair G C
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Replies := encList B
private abbrev O := encOption B

private theorem requests_poly : ComputableInPolyTime requests C G := by
  have body := AffineClauseVolume.deny_poly.comp (flatten L)
  exact (AutarkyProfile.dedup_poly E).comp body

private theorem selected_poly : ComputableInPolyTime AffineClauseBatch.selected (encPair G Replies) G :=
  (map (fst E B)).comp ((filter (snd E B)).comp (ComputableInPolyTime.zip E B))

attribute [local irreducible] requests AffineClauseBatch.selected AffineSharedElimination.run in
theorem falseFacts_poly : ComputableInPolyTime falseFacts Q G := by
  have ask := requests_poly.comp (snd G C)
  let sent := (fst G C).prod ask
  exact selected_poly.comp (ask.prod (AffineSharedElimination.run_poly.comp sent).snd')

private theorem invertedPin_poly :
    ComputableInPolyTime (fun l : Literal Nat => AffineClauseLearning.pin (AffineClauseVolume.opposite l)) L E :=
  AffineClauseLearning.pin_poly.comp ((fst encNat B).prod (bool_not.comp (snd encNat B)))

private theorem stripDead_poly : ComputableInPolyTime (fun p : AffineRows.Equations × Clause Nat => stripDead p.1 p.2)
    (encPair G R) R := by
  let inp := encPair G R
  let row := snd G R
  let fact := (fst inp L).fst'
  let request := invertedPin_poly.comp (snd inp L)
  exact filterWithInput row (bool_not.comp (contains fact request))

attribute [local irreducible] falseFacts stripDead in
theorem liveBody_poly : ComputableInPolyTime liveBody Q C := by
  have each : ComputableInPolyTime
      (fun p : (AffineRows.Equations × CNF Nat) × Clause Nat => stripDead p.1.1 p.2) (encPair Q R) R :=
    stripDead_poly.comp ((fst Q R).fst'.prod (snd Q R))
  have across : ComputableInPolyTime (fun p : AffineRows.Equations × CNF Nat => p.2.map (stripDead p.1)) Q C :=
    mapWithInput (encIn := Q) (encA := R)
      (f := fun (p : AffineRows.Equations × CNF Nat) r => stripDead p.1 r) (snd G C) each
  exact across.comp (falseFacts_poly.prod (snd G C))

attribute [local irreducible] liveBody AffineClauseBatch.trim in
theorem tidy_poly : ComputableInPolyTime tidy Q Q :=
  (fst G C).prod (AffineClauseBatch.trim_poly.comp ((fst G C).prod liveBody_poly))

theorem pieces_poly : ComputableInPolyTime pieces Q (encList Q) :=
  Joint.packets_poly.comp tidy_poly

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q O :=
  CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect_poly.comp
    ((map (AffineObservationRank.solve_poly cap)).comp pieces_poly)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Components

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open ColumnQuotient (Positive Distinct mixed quotient)
open SemanticPivotFactor

set_option maxHeartbeats 1750000
set_option maxRecDepth 11000
attribute [local irreducible] ComputableInPolyTime

def quick (cap : Nat) (f : CNF Nat) : Option Bool :=
  AffineObservationRank.Components.solve cap (mixed (quotient f))

theorem quick_exact {cap : Nat} {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) (hit : quick cap p = some b) :
    b = true ↔ p.OneSatisfiable := by
  have shape := (PositiveOneInExactThreeSATThree.syntaxCheck_iff p).mp valid
  have pos : Positive p := (OneSAT.positiveCheck_iff p).mp shape.2.1
  have nd : Distinct p := fun r hr => (shape.1 r hr).2
  have width : ∀ r ∈ p,r.length ≤ 3 := fun r hr => (shape.1 r hr).1.le
  exact (AffineObservationRank.Components.solve_exact hit).trans
    ((ColumnQuotient.mixed_sat (ColumnQuotient.quotient_positive pos) (ColumnQuotient.quotient_width width)).trans
      (ColumnQuotient.quotient_sat pos nd))

def compactSolve (cap : Nat) (p : CNF Nat) : Option Bool :=
  (quick cap p).orElse (fun _ => ObservationRank.compactSolve cap p)

theorem compactSolve_exact {cap : Nat} {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) (hit : compactSolve cap p = some b) :
    b = true ↔ p.OneSatisfiable := by
  cases inspected : quick cap p with
  | none => exact ObservationRank.compactSolve_exact valid (by simpa [compactSolve,inspected] using hit)
  | some v =>
    have eq : v = b := by simpa [compactSolve,inspected] using hit
    subst v
    exact quick_exact valid inspected

def solveRecovered (cap : Nat) (f : CNF Nat) : Option Bool :=
  (recoverPositive f).bind (compactSolve cap)

theorem solveRecovered_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveRecovered cap f = some b) : b = true ↔ f.Satisfiable := by
  cases decoded : recoverPositive f with
  | none => simp [solveRecovered,decoded] at hit
  | some p =>
    exact (compactSolve_exact (recover_shape decoded) (by simpa [solveRecovered,decoded] using hit)).trans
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
  (AffineObservationRank.Components.solve_poly cap).comp
    (ColumnQuotient.mixed_poly.comp ColumnQuotient.quotient_poly)

attribute [local irreducible] quick ObservationRank.compactSolve in
theorem compactSolve_poly (cap : Nat) : ComputableInPolyTime (compactSolve cap) C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (quick_poly cap)
    (ObservationRank.compactSolve_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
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

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ObservationComponents
