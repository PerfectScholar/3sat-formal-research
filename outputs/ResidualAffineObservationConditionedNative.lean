import ResidualAffineObservationConditioned
import ResidualAffineObservationComponentsNative
import ResidualAffineAdaptiveOrbitNative
import ResidualAffinePhaseMaskSeparatorNative
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query Satisfiable)
open AffineClauseLearning (pin_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
attribute [local irreducible] ComputableInPolyTime

open AffineDenialFusion.PhaseCover.Adaptive
local notation "interfacePolynomial" =>
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.candidates_poly

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev W := encList B
private abbrev O := encOption B
private abbrev Q := encPair G C
private abbrev Side := encPair Q K
private abbrev Packet := encPair Side W

attribute [local irreducible] AffineTriangularPivots.pivots List.dedup in
theorem cutBasis_poly :
    ComputableInPolyTime (fun p : AffineRows.Equations × List Nat => cutBasis p.1 p.2) (encPair G K) K := by
  have homogeneousTime : ComputableInPolyTime homogeneous G G := Orbit.kernel_poly
  let input := encPair G K
  have base : ComputableInPolyTime (fun p : AffineRows.Equations × List Nat => homogeneous p.1) input G :=
    homogeneousTime.comp (fst G K)
  have names : ComputableInPolyTime (fun p : AffineRows.Equations × List Nat => p.2.dedup) input K :=
    (AutarkyProfile.dedup_poly N).comp (snd G K)
  unfold cutBasis
  exact AffineTriangularPivots.pivots_poly.comp (base.prod names)

private theorem phasePins_poly :
    ComputableInPolyTime (fun p : List Nat × List Bool => phasePins p.1 p.2) (encPair K W) G :=
  (map pin_poly).comp (ComputableInPolyTime.zip N B)

attribute [local irreducible] phasePins in
theorem condition_poly :
    ComputableInPolyTime (fun p : (Query × List Nat) × List Bool => condition p.1.1 p.1.2 p.2)
      Packet Q := by
  let args := fst Side W
  let pins := phasePins_poly.comp (args.snd'.prod (snd Side W))
  exact (listAppend' pins args.fst'.fst').prod args.fst'.snd'

attribute [local irreducible] Components.solve condition ClosedComponentSqueeze.assignments Separator.somePhase in
theorem atBasis_poly (phaseCap localCap : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => atBasis phaseCap localCap p.1 p.2) Side O := by
  let chosen := snd Q K
  have words := (ClosedComponentSqueeze.assignments_poly phaseCap).comp chosen
  let replies := mapWithInput (f := fun (p : Query × List Nat) w =>
    Components.solve localCap (condition p.1 p.2 w)) words ((Components.solve_poly localCap).comp condition_poly)
  let guard := unary_le' ((length_list N).comp chosen) (const (encOut := encUnary) phaseCap)
  exact (guard.ite (Separator.somePhase_poly.comp replies) (const none)).of_enc_eq (fun _ => by
    simp only [atBasis,decide_eq_true_eq,Function.comp_apply])

attribute [local irreducible] cutBasis atBasis in
theorem inspect_poly (phaseCap localCap : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => inspect phaseCap localCap p.1 p.2) Side O :=
  (atBasis_poly phaseCap localCap).comp
    ((fst Q K).prod (cutBasis_poly.comp ((fst Q K).fst'.prod (snd Q K))))

theorem catalogue_poly (width : Nat) :
    ComputableInPolyTime (catalogue width) K (encList K) := by
  induction width with
  | zero => exact interfacePolynomial 0
  | succ k ih => exact listAppend' ih (interfacePolynomial (k+1))

theorem search_poly (width localCap : Nat) : ComputableInPolyTime (search width localCap) Q O := by
  let active := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact findSome_poly (offer := inspect width localCap) ((catalogue_poly width).comp active)
    (inspect_poly width localCap)

/-- Split already independent packets before any pin search, and split again in each phase. -/
def packetSolve (width localCap : Nat) (q : Query) : Option Bool :=
  (AffineObservationRank.solve localCap q).orElse (fun _ => search width localCap q)

theorem packetSolve_exact {width localCap : Nat} {q : Query} {b : Bool}
    (hit : packetSolve width localCap q = some b) : b = true ↔ Satisfiable q := by
  cases first : AffineObservationRank.solve localCap q with
  | none => exact search_exact (by simpa [packetSolve,first] using hit)
  | some a =>
    have same : a = b := by simpa [packetSolve,first] using hit
    subst a
    exact AffineObservationRank.solve_exact first

theorem packetSolve_available_of_search {width localCap : Nat} {q : Query}
    (ready : (search width localCap q).isSome = true) : (packetSolve width localCap q).isSome = true := by
  cases first : AffineObservationRank.solve localCap q <;> simp [packetSolve,first,ready]

attribute [local irreducible] search AffineObservationRank.solve in
theorem packetSolve_poly (width localCap : Nat) : ComputableInPolyTime (packetSolve width localCap) Q O := by
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) (AffineObservationRank.solve_poly localCap)
    (search_poly width localCap) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases h : AffineObservationRank.solve localCap q <;> simp [packetSolve,h]

def solve (width localCap : Nat) (q : Query) : Option Bool :=
  GuardFactor.collect ((Components.pieces q).map (packetSolve width localCap))

theorem solve_exact {width localCap : Nat} {q : Query} {b : Bool}
    (hit : solve width localCap q = some b) : b = true ↔ Satisfiable q := by
  let rs := (Components.pieces q).map (packetSolve width localCap)
  by_cases bad : rs.any (· == some false) = true
  · have same : false = b := by simpa [solve,GuardFactor.collect,rs,bad] using hit
    subst b
    obtain ⟨_,listed,no⟩ := List.any_eq_true.mp bad
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp listed
    exact iff_of_false Bool.false_ne_true fun sat =>
      Bool.false_ne_true ((packetSolve_exact (beq_iff_eq.mp no)).mpr ((Components.pieces_sat q).mp sat p used))
  · by_cases all : rs.all (· == some true) = true
    · have same : true = b := by simpa [solve,GuardFactor.collect,rs,bad,all] using hit
      subst b
      refine iff_of_true rfl ((Components.pieces_sat q).mpr fun p hp => ?_)
      have answer := beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem hp))
      exact (packetSolve_exact answer).mp rfl
    · simp [solve,GuardFactor.collect,rs,bad,all] at hit

theorem solve_available {width localCap : Nat} {q : Query}
    (decided : ∀ p ∈ Components.pieces q,(packetSolve width localCap p).isSome = true) :
    (solve width localCap q).isSome = true := by
  let rs := (Components.pieces q).map (packetSolve width localCap)
  by_cases bad : rs.any (· == some false) = true
  · simp [solve,GuardFactor.collect,rs,bad]
  · have all : rs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro r hr
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      have ready := decided p hp
      cases h : packetSolve width localCap p with
      | none => simp [h] at ready
      | some b =>
        cases b
        · exact (bad (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem hp,by simp [h]⟩)).elim
        · rfl
    simp [solve,GuardFactor.collect,rs,bad,all]

theorem solve_poly (width localCap : Nat) : ComputableInPolyTime (solve width localCap) Q O :=
  GuardFactor.collect_poly.comp ((map (packetSolve_poly width localCap)).comp Components.pieces_poly)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ConditionedComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open ColumnQuotient (Positive Distinct quotient mixed)
open SemanticPivotFactor

set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
attribute [local irreducible] ComputableInPolyTime

def quick (width localCap : Nat) (p : CNF Nat) : Option Bool :=
  AffineObservationRank.Conditioned.solve width localCap (mixed (quotient p))

theorem quick_exact {width localCap : Nat} {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) (hit : quick width localCap p = some b) :
    b = true ↔ p.OneSatisfiable := by
  have shape := (PositiveOneInExactThreeSATThree.syntaxCheck_iff p).mp valid
  have pos : Positive p := (OneSAT.positiveCheck_iff p).mp shape.2.1
  have nd : Distinct p := fun r hr => (shape.1 r hr).2
  have width3 : ∀ r ∈ p,r.length ≤ 3 := fun r hr => (shape.1 r hr).1.le
  exact (AffineObservationRank.Conditioned.solve_exact hit).trans
    ((ColumnQuotient.mixed_sat (ColumnQuotient.quotient_positive pos) (ColumnQuotient.quotient_width width3)).trans
      (ColumnQuotient.quotient_sat pos nd))

def compactSolve (width localCap : Nat) (p : CNF Nat) : Option Bool :=
  (quick width localCap p).orElse (fun _ => ObservationComponents.compactSolve localCap p)

theorem compactSolve_exact {width localCap : Nat} {p : CNF Nat} {b : Bool}
    (valid : PositiveOneInExactThreeSATThree.syntaxCheck p = true) (hit : compactSolve width localCap p = some b) :
    b = true ↔ p.OneSatisfiable := by
  cases inspected : quick width localCap p with
  | none => exact ObservationComponents.compactSolve_exact valid (by simpa [compactSolve,inspected] using hit)
  | some v =>
    have eq : v = b := by simpa [compactSolve,inspected] using hit
    subst v
    exact quick_exact valid inspected

def solveRecovered (width localCap : Nat) (f : CNF Nat) : Option Bool :=
  (recoverPositive f).bind (compactSolve width localCap)

theorem solveRecovered_exact {width localCap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveRecovered width localCap f = some b) : b = true ↔ f.Satisfiable := by
  cases decoded : recoverPositive f with
  | none => simp [solveRecovered,decoded] at hit
  | some p =>
    exact (compactSolve_exact (recover_shape decoded) (by simpa [solveRecovered,decoded] using hit)).trans
      (recover_sat decoded).symm

def solve (width localCap : Nat) (f : CNF Nat) : Option Bool :=
  (solveRecovered width localCap f).orElse (fun _ => solveJoint f)

theorem solve_exact {width localCap : Nat} {f : CNF Nat} {b : Bool} (width3 : ∀ r ∈ f,r.length ≤ 3)
    (hit : solve width localCap f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases h : solveRecovered width localCap f with
  | none => exact solveJoint_exact (by simpa [solve,h] using hit)
  | some v =>
    have eq : v = b := by simpa [solve,h] using hit
    subst v
    exact (solveRecovered_exact h).trans (and_iff_right width3).symm

attribute [local irreducible] toPositiveOneInExactThreeSATThree HardImage.image compactSolve in
theorem solve_image (width localCap : Nat) (f : CNF Nat) :
    solve width localCap (HardImage.image f) = compactSolve width localCap (toPositiveOneInExactThreeSATThree f) := by
  unfold solve solveRecovered
  rw [recover_image,HardImage.image_declines]
  cases got : compactSolve width localCap (toPositiveOneInExactThreeSATThree f) <;> simp [got]

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

theorem quick_poly (width localCap : Nat) : ComputableInPolyTime (quick width localCap) C O :=
  (AffineObservationRank.Conditioned.solve_poly width localCap).comp
    (ColumnQuotient.mixed_poly.comp ColumnQuotient.quotient_poly)

attribute [local irreducible] quick ObservationComponents.compactSolve in
theorem compactSolve_poly (width localCap : Nat) : ComputableInPolyTime (compactSolve width localCap) C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (quick_poly width localCap)
    (ObservationComponents.compactSolve_poly localCap) ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  cases got : quick width localCap f <;> simp [compactSolve,got]

attribute [local irreducible] recoverPositive compactSolve in
theorem solveRecovered_poly (width localCap : Nat) : ComputableInPolyTime (solveRecovered width localCap) C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) p => compactSolve width localCap p)
    recoverPositive_poly (const none) ((compactSolve_poly width localCap).comp (snd C C))).of_enc_eq
  intro f
  cases got : recoverPositive f <;> simp [solveRecovered,got]

attribute [local irreducible] solveRecovered solveJoint in
theorem solve_poly (width localCap : Nat) : ComputableInPolyTime (solve width localCap) C O := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (solveRecovered_poly width localCap) solveJoint_poly ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  cases got : solveRecovered width localCap f <;> simp [solve,got]

attribute [local irreducible] solve compactSolve HardImage.image toPositiveOneInExactThreeSATThree in
theorem P_eq_NP_of_coverage {width localCap : Nat}
    (covered : ∀ f, ∃ b, compactSolve width localCap (toPositiveOneInExactThreeSATThree f) = some b)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let answer (f : CNF Nat) := (solve width localCap f).getD false
  have time : ComputableInPolyTime answer C B := optionGetDWithInput (solve_poly width localCap) (const false)
  refine HardImage.P_eq_NP_of_image_solver answer time (fun f => ?_) enc
  obtain ⟨b,ready⟩ := covered f
  have hit : solve width localCap (HardImage.image f) = some b := (solve_image width localCap f).trans ready
  have width3 : ∀ r ∈ HardImage.image f,r.length ≤ 3 :=
    fun r hr => ((HardImage.image_shape f).1.1 r hr).1.le
  have agrees : b = true ↔ HardImage.image f ∈ ThreeSAT := solve_exact width3 hit
  have narrow : HardImage.image f ∈ ThreeSAT ↔ (HardImage.image f).Satisfiable := and_iff_right width3
  simpa [answer,hit] using agrees.trans narrow

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.ConditionedComponents
