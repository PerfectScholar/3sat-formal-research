import ResidualCyclicWindowAffineDirectedThreatClosureCompile

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open PortSymmetry (Bits Table Scope Oracle)
open SharedAffineDenialReplay (encBook)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)

set_option maxHeartbeats 2700000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime clauseCheck GuardImplicationTable.build

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev S := encPair G F
private abbrev P := encPair B B
private abbrev T := encPair P P
private abbrev K := encPair N N
private abbrev O := GuardImplicationTable.encOracle
private abbrev D := encPair K T
private abbrev Inputs := encPair S L
private abbrev Out := encOption B

private theorem first_poly :
    ComputableInPolyTime (fun r : Clause Nat => r.headD (0,false)) R L :=
  headD (encA := L) (encL := R) (0,false)

private theorem second_poly :
    ComputableInPolyTime (fun r : Clause Nat => r.tail.headD (r.headD (0,false))) R L :=
  listHeadDWithInput (listTail L) first_poly

private theorem scope_poly : ComputableInPolyTime PortSymmetry.scope R K :=
  first_poly.fst'.prod second_poly.fst'

private theorem forbidden_poly : ComputableInPolyTime forbidden R P :=
  (bool_not.comp first_poly.snd').prod (bool_not.comp second_poly.snd')

private theorem denyWord_poly :
    ComputableInPolyTime (fun p : Scope × Bits => denyWord p.1 p.2) (encPair K P) R := by
  let key := fst K P
  let bit := snd K P
  let first := key.fst'.prod (bool_not.comp bit.fst')
  let second := key.snd'.prod (bool_not.comp bit.snd')
  exact cons' first (cons' second (const []))

private theorem allowed_poly :
    ComputableInPolyTime (fun p : (Oracle × Scope) × Bits => PortSymmetry.allowed p.1.1 p.1.2 p.2)
      (encPair (encPair O K) P) B := by
  let q := fst (encPair O K) P
  let body := denyWord_poly.comp (q.snd'.prod (snd (encPair O K) P))
  exact bool_not.comp (clauseCheck_poly.comp (q.fst'.prod body))

attribute [local irreducible] PortSymmetry.allowed in
private theorem tableAt_poly :
    ComputableInPolyTime (fun p : Oracle × Scope => PortSymmetry.tableAt p.1 p.2) (encPair O K) T := by
  let query (a b : Bool) := allowed_poly.comp ((id' (encIn := encPair O K)).prod (const (encOut := P) (a,b)))
  exact ((query false false).prod (query false true)).prod ((query true false).prod (query true true))

private theorem avoiding_poly :
    ComputableInPolyTime (fun p : Table × Bits => avoiding p.1 p.2) (encPair T P) T :=
  ComputableInPolyTime.of_finite _

attribute [local irreducible] avoiding PortSymmetry.tableAt forbidden PortSymmetry.scope in
private theorem rowTable_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => rowTable p.1 p.2) (encPair O R) T := by
  let o := fst O R
  let r := snd O R
  let b := o.fst'
  let pair := b.prod b
  let old := tableAt_poly.comp (o.prod (scope_poly.comp r))
  exact ((listIsEmpty' L).comp r).ite (pair.prod pair)
    (avoiding_poly.comp (old.prod (forbidden_poly.comp r)))

private theorem retained_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => PortSymmetry.Repair.retained p.1 p.2)
      (encPair F L) F := by
  let r := snd (encPair F L) R
  let l := (fst (encPair F L) R).snd'
  have keep : ComputableInPolyTime (fun p : (CNF Nat × Literal Nat) × Clause Nat => !(p.2.contains p.1.2))
      (encPair (encPair F L) R) B := (bool_not.comp (contains r l)).of_enc_eq fun _ => rfl
  exact filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => !(r.contains p.2)) (fst F L) keep

private abbrev Cache := encPair encBook (encPair F F)

attribute [local irreducible] denyWord PortSymmetry.scope in
private theorem readings_poly : ComputableInPolyTime readings R F := by
  let src := fst R P
  let read := snd R P
  let word := denyWord_poly.comp ((scope_poly.comp src).prod read)
  let alternatives := mapWithInput (f := fun r w => denyWord (PortSymmetry.scope r) w)
    (const (encIn := R) (encOut := encList P) PortSymmetry.words) word
  exact (listIsEmpty' L).ite (const [[]]) alternatives

attribute [local irreducible] readings PortSymmetry.Repair.retained in
theorem threats_poly : ComputableInPolyTime (fun p : State × Literal Nat => threats p.1 p.2) Inputs F := by
  let kept := retained_poly.comp ((fst S L).snd'.prod (snd S L))
  exact (AutarkyProfile.dedup_poly R).comp ((flatten R).comp ((map readings_poly).comp kept))

attribute [local irreducible] SourceEnvelope.envelope in
private theorem source_state_poly :
    ComputableInPolyTime (fun p : State × Literal Nat => sourceState p.1 p.2) Inputs S :=
  (fst S L).fst'.prod SourceEnvelope.envelope_poly

theorem rejects_poly :
    ComputableInPolyTime (fun p : Conditional.Env × Clause Nat => rejects p.1 p.2)
      (encPair Cache R) B :=
  (GuardImplicationTable.build_poly.comp Conditional.query_poly).fst'

attribute [local irreducible] rejects threats in
theorem learned_poly : ComputableInPolyTime (fun p : State × Literal Nat => learned p.1 p.2) Inputs F := by
  let p := fst (encPair Cache F) R
  let r := snd (encPair Cache F) R
  let filterRows := filterWithInput (test := fun (q : Conditional.Env × CNF Nat) c => rejects q.1 c)
    (snd Cache F) (rejects_poly.comp (p.fst'.prod r))
  exact filterRows.comp ((Conditional.setup_poly.comp source_state_poly).prod threats_poly)

theorem augmented_poly : ComputableInPolyTime (fun p : State × Literal Nat => augmented p.1 p.2) Inputs F :=
  listAppend' SourceEnvelope.envelope_poly learned_poly

attribute [local irreducible] PortSymmetry.Repair.retained rowTable PortSymmetry.scope in
private theorem catalogue_against_poly : ComputableInPolyTime
    (fun p : (State × Literal Nat) × CNF Nat => catalogueAgainst p.1.1 p.1.2 p.2)
    (encPair Inputs F) (encList D) := by
  let params := fst Inputs F
  let pair := params.fst'.snd'.prod params.snd'
  let o := GuardImplicationTable.build_poly.comp (snd Inputs F)
  let rows := ((AutarkyProfile.dedup_poly R).comp retained_poly).comp pair
  let cache := encPair O F
  let r := snd cache R
  let packet := (scope_poly.comp r).prod (rowTable_poly.comp ((fst cache R).fst'.prod r))
  let collect := mapWithInput (f := fun (p : Oracle × CNF Nat) r => (PortSymmetry.scope r,rowTable p.1 r))
    (snd O F) packet
  exact collect.comp (o.prod rows)

private theorem directions_poly :
    ComputableInPolyTime PortSymmetry.Repair.Homogeneous.directions G G :=
  map (encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N (id' (encIn := E))) (const false))

attribute [local irreducible] catalogueAgainst emit PortSymmetry.Repair.Homogeneous.directions in
theorem compile_against_poly : ComputableInPolyTime
    (fun p : (State × Literal Nat) × CNF Nat => compileAgainst p.1.1 p.1.2 p.2)
    (encPair Inputs F) S := by
  let reports := (map emit_poly).comp catalogue_against_poly
  let aff := (flatten E).comp ((map (fst G F)).comp reports)
  let ordinary := (flatten R).comp ((map (snd G F)).comp reports)
  let params := fst Inputs F
  let kernel := directions_poly.comp params.fst'.fst'
  let pin := encAffineEquation_mk_polyTime N (cons' params.snd'.fst' (const [])) (const true)
  exact (cons' pin (listAppend' kernel aff)).prod ordinary

theorem catalogue_poly : ComputableInPolyTime (fun p : State × Literal Nat => catalogue p.1 p.2)
    Inputs (encList D) :=
  catalogue_against_poly.comp (id'.prod augmented_poly)

theorem compile_poly : ComputableInPolyTime (fun p : State × Literal Nat => compile p.1 p.2)
    Inputs S :=
  compile_against_poly.comp (id'.prod augmented_poly)

attribute [local irreducible] compile ShortRepair.decideState in
theorem mask_poly : ComputableInPolyTime (fun p : State × Literal Nat => mask p.1 p.2) Inputs Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (ShortRepair.decideState_poly.comp compile_poly) (const none)

#print axioms learned_poly
#print axioms augmented_poly
#print axioms compile_poly
#print axioms mask_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure
