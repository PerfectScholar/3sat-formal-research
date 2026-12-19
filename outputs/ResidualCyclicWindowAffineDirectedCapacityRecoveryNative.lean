import ResidualCyclicWindowAffineDirectedCapacityRecovery

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open AffineRows (Eqn)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev S := encPair G F
private abbrev W := encList N
private abbrev Ws := encList W
private abbrev O := GuardImplicationTable.encOracle
private abbrev C := encPair O G
private abbrev R := BatchBinary.encRow
private abbrev T := encPair S G
private abbrev Out := encOption B

theorem bank_poly : ComputableInPolyTime bank W Ws :=
  listAppend' (Interface.candidates_poly 1) (listAppend' (Interface.candidates_poly 2) (Interface.candidates_poly 3))

private theorem row_poly : ComputableInPolyTime (fun vs : List Nat => (⟨vs,true⟩ : Eqn)) W E :=
  encAffineEquation_mk_polyTime N id' (const true)

private theorem exclusive_names_poly : ComputableInPolyTime
    (fun p : GuardImplicationTable.Oracle × List Nat => CapacityBranch.exclusive p.1 ⟨p.2,true⟩)
      (encPair O W) B := by
  let p := encPair O W
  let left := fst p N
  let acc := fst (encPair p N) N
  let y := snd (encPair p N) N
  let reads := (acc.snd'.prod (const (encOut := B) true)).prod (y.prod (const (encOut := B) false))
  let precedes := GuardImplicationTable.precedes_poly.comp (acc.fst'.fst'.prod reads)
  let test := bool_or' (beq acc.snd' y) precedes
  let inner := allWithInput
    (test := fun (q : (GuardImplicationTable.Oracle × List Nat) × Nat) y =>
      q.2 == y || GuardImplicationTable.precedes q.1.1 (q.2,true) (y,false))
    left.snd' test
  exact allWithInput
    (test := fun (q : GuardImplicationTable.Oracle × List Nat) x =>
      q.2.all fun y => x == y || GuardImplicationTable.precedes q.1 (x,true) (y,false))
    (snd O W) inner

attribute [local irreducible] CapacityBranch.exclusive AffineWidthTwo.implies in
private theorem admit_poly : ComputableInPolyTime (fun p : Cache × List Nat => admit p.1 p.2) (encPair C W) B := by
  let p := fst C W
  let vs := snd C W
  exact bool_and' (exclusive_names_poly.comp (p.fst'.prod vs))
    (AffineWidthTwo.implies_poly.comp (p.snd'.prod (row_poly.comp vs)))

private theorem prepare_poly : ComputableInPolyTime prepare S C :=
  (GuardImplicationTable.build_poly.comp (snd G F)).prod (fst G F)

attribute [local irreducible] prepare bank admit in
theorem recover_poly : ComputableInPolyTime recover S G := by
  let p := fst (encPair C Ws) W
  let vs := snd (encPair C Ws) W
  let filtered := filterWithInput (test := fun (p : Cache × List (List Nat)) vs => admit p.1 vs)
    (snd C Ws) (admit_poly.comp (p.fst'.prod vs))
  let vocabulary := (CNF.computableInPolyTime_distinctVars N).comp (snd G F)
  exact (((map row_poly).comp filtered).comp (prepare_poly.prod (bank_poly.comp vocabulary))).of_enc_eq
    fun _ => rfl

attribute [local irreducible] recover in
private theorem trial_poly : ComputableInPolyTime trial S T :=
  id'.prod recover_poly

private theorem trial_formula_poly : ComputableInPolyTime trialFormula T F := by
  let p := fst S G
  let board := snd S G
  exact listAppend' p.snd' (AffineHallDemands.demands_poly.comp board)

private theorem trial_covers_poly : ComputableInPolyTime trialCovers T B :=
  SignedCoverStream.implies_poly.comp ((snd S G).prod (fst S G).fst')

attribute [local irreducible] trialCovers in
private theorem certify_poly : ComputableInPolyTime (fun p : Trial × Bool => certify p.1 p.2) (encPair T B) Out :=
  (snd T B).ite ((trial_covers_poly.comp (fst T B)).ite (const (some true)) (const none)) (const (some false))

attribute [local irreducible] trial certify trialFormula WidePairSupport.Capacity.inspect in
theorem check_poly : ComputableInPolyTime check S Out :=
  (optionElimWithInput (body := certify)
    (WidePairSupport.Capacity.inspect_poly.comp trial_formula_poly) (const none) certify_poly).comp trial_poly

attribute [local irreducible] check XORSAT.solve in
theorem decide_on_poly : ComputableInPolyTime decideOn S Out :=
  (XORSAT.computableInPolyTime_solve.comp (fst G F)).ite check_poly (const (some false))

attribute [local irreducible] decideOn CapacityBranch.condition in
theorem decide_denied_poly : ComputableInPolyTime (fun p : State × Clause Nat => decideDenied p.1 p.2)
    (encPair S R) Out := decide_on_poly.comp CapacityBranch.condition_poly

#print axioms bank_poly
#print axioms recover_poly
#print axioms check_poly
#print axioms decide_denied_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery
