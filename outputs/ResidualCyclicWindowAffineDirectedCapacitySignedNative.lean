import ResidualCyclicWindowAffineDirectedCapacitySigned

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed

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
private abbrev O := GuardImplicationTable.encOracle
private abbrev C := encPair O G
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev T := encPair S F
private abbrev J := encPair C E
private abbrev Out := encOption B

theorem equation_poly : ComputableInPolyTime equation R E := by
  let values := map (bool_not.comp (snd N B))
  let rhs := bool_not.comp (XORSAT.computableInPolyTime_sum.comp (listToBits.comp values))
  exact (encAffineEquation_mk_polyTime N (map (fst N B)) rhs).of_enc_eq fun r => by
    simp [equation,Bool.add_eq_xor,Function.comp_def]

theorem variants_poly : ComputableInPolyTime variants W F := by
  have count := unary_min' (length_list N) (const 3)
  have bound : PolyBounded (fun vs : List Nat => (W vs).length) (fun vs => 2 ^ min vs.length 3) :=
    (PolyBounded.const 8).mono fun vs => Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)
  have words := bitsEnumList_of_polyBounded count bound
  let asn := (ComputableInPolyTime.zip N B).comp ((fst W encBits).prod (bitsToList.comp (snd W encBits)))
  exact mapWithInput (f := fun (vs : List Nat) word => vs.zip word) words asn

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

attribute [local irreducible] GuardImplicationTable.precedes in
private theorem exclusive_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Clause Nat =>
    exclusive p.1 p.2) (encPair O R) B := by
  let p := encPair O R
  let left := fst p L
  let acc := fst (encPair p L) L
  let y := snd (encPair p L) L
  let reads := acc.snd'.prod (negate_poly.comp y)
  let precedes := GuardImplicationTable.precedes_poly.comp (acc.fst'.fst'.prod reads)
  let test := bool_or' (beq acc.snd' y) precedes
  let inner := allWithInput
    (test := fun (q : (GuardImplicationTable.Oracle × Clause Nat) × Literal Nat) y =>
      q.2 == y || GuardImplicationTable.precedes q.1.1 q.2 y.negate)
    left.snd' test
  exact allWithInput
    (test := fun (q : GuardImplicationTable.Oracle × Clause Nat) l =>
      q.2.all fun k => l == k || GuardImplicationTable.precedes q.1 l k.negate)
    (snd O R) inner

attribute [local irreducible] equation exclusive in
private theorem fits_poly : ComputableInPolyTime (fun p : (Cache × Eqn) × Clause Nat =>
    fits p.1.1.1 p.1.2 p.2) (encPair J R) B := by
  let j := fst J R
  let r := snd J R
  let signE := encAffineEquation_rhs_polyTime N j.snd'
  let signR := encAffineEquation_rhs_polyTime N (equation_poly.comp r)
  exact bool_and' (beq signR signE) (exclusive_poly.comp (j.fst'.fst'.prod r))

attribute [local irreducible] variants fits AffineWidthTwo.implies in
theorem nominate_poly : ComputableInPolyTime (fun p : Cache × Eqn => nominate p.1 p.2) J (encOption R) := by
  let e := snd C E
  let opts := variants_poly.comp (encAffineEquation_vars_polyTime N e)
  let hit := findWithInput (test := fun (p : Cache × Eqn) r => fits p.1.1 p.2 r) opts fits_poly
  let j := fst J R
  let good := AffineWidthTwo.implies_poly.comp (j.fst'.snd'.prod j.snd')
  let result := optionElimWithInput
    (body := fun (p : Cache × Eqn) r => if AffineWidthTwo.implies (p.1.2,p.2) then some r else none)
    hit (const none) (good.ite ((optionSome R).comp (snd J R)) (const none))
  refine result.of_enc_eq fun p => ?_
  cases h : (variants p.2.vars).find? (fits p.1.1 p.2) <;> simp [nominate,h,Option.filter]

private theorem prepare_poly : ComputableInPolyTime Recovery.prepare S C :=
  (GuardImplicationTable.build_poly.comp (snd G F)).prod (fst G F)

attribute [local irreducible] Recovery.bank AffineWidthTwo.alternatives in
private theorem candidates_poly : ComputableInPolyTime candidates F G := by
  let ns := CNF.computableInPolyTime_distinctVars N
  let small := Recovery.bank_poly.comp ns
  exact flatMapWithInput (f := fun (_ : CNF Nat) vs => AffineWidthTwo.alternatives vs)
    small (AffineWidthTwo.alternatives_poly.comp (snd F W))

attribute [local irreducible] Recovery.prepare candidates nominate in
theorem recover_poly : ComputableInPolyTime recover S F := by
  let source := candidates_poly.comp (snd G F)
  let pick := nominate_poly.comp ((prepare_poly.comp (fst S E)).prod (snd S E))
  let emit := optionElimWithInput (body := fun (_ : State × Eqn) r => [r])
    pick (const []) (cons' (snd (encPair S E) R) (const []))
  let joined := flatMapWithInput (f := fun (s : State) e => (nominate (Recovery.prepare s) e).elim [] (fun r => [r]))
    source emit
  refine joined.of_enc_eq fun s => ?_
  apply congrArg F
  change (candidates s.2).filterMap (nominate (Recovery.prepare s)) =
    (candidates s.2).flatMap (fun e => (nominate (Recovery.prepare s) e).elim [] (fun r => [r]))
  generalize (candidates s.2) = used
  induction used with
  | nil => rfl
  | cons e rest ih => cases h : nominate (Recovery.prepare s) e <;> simp [h,ih]

attribute [local irreducible] recover in
private theorem trial_poly : ComputableInPolyTime trial S T :=
  id'.prod recover_poly

private theorem trial_formula_poly : ComputableInPolyTime trialFormula T F :=
  listAppend' (fst S F).snd' (snd S F)

private theorem trial_covers_poly : ComputableInPolyTime trialCovers T B :=
  SignedCoverStream.implies_poly.comp (((map equation_poly).comp (snd S F)).prod (fst S F).fst')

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

#print axioms equation_poly
#print axioms variants_poly
#print axioms nominate_poly
#print axioms recover_poly
#print axioms decide_denied_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed
