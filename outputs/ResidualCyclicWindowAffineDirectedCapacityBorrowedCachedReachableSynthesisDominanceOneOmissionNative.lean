import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmission
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 18000
set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encPinOracle
private abbrev M := encPair L L
private abbrev P := encPair (encPair R L) (encPair M M)
private abbrev Ps := encList P
private abbrev D := encPair O Ps
private abbrev Q := encPair D P
private abbrev Pair := encPair P P
private abbrev Pos := encPair O (encPair F F)

private theorem pair_test_poly :
    ComputableInPolyTime
      (fun p : ((PinOracle × List Plan) × Plan) × Plan => Reachable.together p.1.1.1 p.1.2 p.2)
      (encPair Q P) B := by
  let q := fst Q P
  let r := snd Q P
  exact Reachable.together_poly.comp ((q.fst'.fst'.prod q.snd').prod r)

attribute [local irreducible] Reachable.together in
theorem ready_poly :
    ComputableInPolyTime (fun p : PinOracle × List Plan => ready p.1 p.2) D B := by
  let localScan := allWithInput
    (test := fun (p : (PinOracle × List Plan) × Plan) r => Reachable.together p.1.1 p.2 r)
    (fst D P).snd' pair_test_poly
  exact allWithInput
    (test := fun (p : PinOracle × List Plan) q => p.2.all (Reachable.together p.1 q))
    (snd O Ps) localScan

attribute [local irreducible] Reachable.together in
private theorem conflict_with_poly :
    ComputableInPolyTime (fun p : (PinOracle × List Plan) × Plan => conflictWith p.1.1 p.1.2 p.2)
      Q (encOption Pair) := by
  let next := findWithInput
    (test := fun (p : (PinOracle × List Plan) × Plan) r => !Reachable.together p.1.1 p.2 r)
    (fst D P).snd' (bool_not.comp pair_test_poly)
  let result := (fst Q P).snd'.prod (snd Q P)
  exact optionMapWithInput (f := fun (p : (PinOracle × List Plan) × Plan) r => (p.2,r)) next result

attribute [local irreducible] conflictWith in
theorem first_conflict_poly :
    ComputableInPolyTime (fun p : PinOracle × List Plan => firstConflict p.1 p.2) D (encOption Pair) :=
  findSome_poly (offer := fun (p : PinOracle × List Plan) q => conflictWith p.1 p.2 q)
    (snd O Ps) conflict_with_poly

private theorem survivor_filter_poly :
    ComputableInPolyTime (fun p : List Plan × Clause Nat => survivors p.1 p.2) (encPair Ps R) Ps := by
  let p := fst (encPair Ps R) P
  let q := snd (encPair Ps R) P
  let t := (fst (encPair R L) (encPair M M)).fst'.comp q
  exact filterWithInput (test := fun (p : List Plan × Clause Nat) q => target q != p.2)
    (fst Ps R) (bool_not.comp (beq t p.snd'))

attribute [local irreducible] ready survivors in
private theorem attempt_poly :
    ComputableInPolyTime (fun p : (PinOracle × List Plan) × Plan => attempt p.1.1 p.1.2 p.2)
      Q (encOption Ps) := by
  let p := fst D P
  let q := snd D P
  let t := (fst (encPair R L) (encPair M M)).fst'.comp q
  let rest := survivor_filter_poly.comp (p.snd'.prod t)
  let test := ready_poly.comp (p.fst'.prod rest)
  exact test.ite ((optionSome Ps).comp rest) (const none)

attribute [local irreducible] attempt firstConflict in
theorem select_poly :
    ComputableInPolyTime (fun p : PinOracle × List Plan => select p.1 p.2) D (encOption Ps) := by
  let Step := encPair D Pair
  let p := fst D Pair
  let q := snd D Pair
  let first := attempt_poly.comp (p.prod q.fst')
  let second := attempt_poly.comp (p.prod q.snd')
  let keep := (optionSome Ps).comp (snd Step Ps)
  have branch : ComputableInPolyTime
      (fun p : (PinOracle × List Plan) × (Plan × Plan) =>
        (attempt p.1.1 p.1.2 p.2.1).orElse fun _ => attempt p.1.1 p.1.2 p.2.2)
      Step (encOption Ps) :=
    (optionElimWithInput (body := fun (_ : (PinOracle × List Plan) × (Plan × Plan)) v => some v)
      first second keep).of_enc_eq (fun z => by
        simp only [Function.comp_apply]
        cases attempt z.1.1 z.1.2 z.2.1 <;> rfl)
  exact optionElimWithInput
    (body := fun (p : PinOracle × List Plan) qr =>
      (attempt p.1 p.2 qr.1).orElse fun _ => attempt p.1 p.2 qr.2)
    first_conflict_poly ((optionSome Ps).comp (snd O Ps)) branch

private theorem remaining_poly :
    ComputableInPolyTime (fun p : Clause Nat × Lit => remaining p.1 p.2) (encPair R L) R := by
  let p := fst (encPair R L) L
  let l := snd (encPair R L) L
  exact filterWithInput (test := fun (p : Clause Nat × Lit) l => l != p.2)
    (fst R L) (bool_not.comp (beq l p.snd'))

attribute [local irreducible] remaining in
private theorem clauses_poly : ComputableInPolyTime clauses Ps F :=
  map (remaining_poly.comp (fst (encPair R L) (encPair M M)))

attribute [local irreducible] select Cached.plans Cached.prepare clauses in
theorem rescue_poly :
    ComputableInPolyTime (fun p : PinOracle × CNF Nat => rescue p.1 p.2) (encPair O F) (encOption F) := by
  let prepared := Cached.prepare_poly
  let packed := (fst O F).prod (Cached.plans_poly.comp prepared)
  let result := select_poly.comp packed
  exact optionMapWithInput (f := fun (_ : PinOracle × CNF Nat) qs => clauses qs)
    result (clauses_poly.comp (snd (encPair O F) Ps))

attribute [local irreducible] Dominance.projectRows rescue in
theorem project_rows_poly :
    ComputableInPolyTime (fun p : PinOracle × CNF Nat => projectRows p.1 p.2) (encPair O F) (encOption F) := by
  let keep := (optionSome F).comp (snd (encPair O F) F)
  exact (optionElimWithInput (body := fun (_ : PinOracle × CNF Nat) r => some r)
    Dominance.project_rows_poly rescue_poly keep).of_enc_eq
      (fun p => by
        unfold projectRows
        cases Dominance.projectRows p.1 p.2 <;> rfl)

#print axioms ready_poly
#print axioms first_conflict_poly
#print axioms select_poly
#print axioms rescue_poly
#print axioms project_rows_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission
