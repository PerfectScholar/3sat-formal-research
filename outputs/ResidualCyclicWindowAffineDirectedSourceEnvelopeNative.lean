import ResidualCyclicWindowAffineDirectedSourceEnvelope

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open PortSymmetry (Bits Table Scope Oracle)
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
private abbrev Law := encPair P B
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

private theorem source_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => source p.1 p.2) (encPair F L) F := by
  let lit := snd F L
  let lower := lit.fst'.prod (bool_not.comp lit.snd')
  exact cons' (cons' lower (const (encOut := R) [])) (fst F L)

private theorem retained_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => PortSymmetry.Repair.retained p.1 p.2)
      (encPair F L) F := by
  let r := snd (encPair F L) R
  let l := (fst (encPair F L) R).snd'
  have keep : ComputableInPolyTime (fun p : (CNF Nat × Literal Nat) × Clause Nat => !(p.2.contains p.1.2))
      (encPair (encPair F L) R) B := (bool_not.comp (contains r l)).of_enc_eq fun _ => rfl
  exact filterWithInput (test := fun (p : CNF Nat × Literal Nat) r => !(r.contains p.2)) (fst F L) keep

attribute [local irreducible] source AffineFrameFeedback.enrich ShortRepair.hidden AffineRows.project in
theorem background_poly : ComputableInPolyTime (fun p : State × Literal Nat => background p.1 p.2) Inputs G := by
  simp only [background,ShortRepair.project,ShortRepair.hidden]
  let s := fst S L
  let old := source_poly.comp (s.snd'.prod (snd S L))
  let conditioned := AffineFrameFeedback.enrich_poly.comp (s.fst'.prod old)
  let gone := AffineAbsorption.hidden_poly.comp (id'.prod (const []))
  exact AffineRows.project_poly.comp (((fst G F).prod gone).comp conditioned)

attribute [local irreducible] source background AffineWidthTwo.consequences AffineWidthTwo.asCNF in
theorem envelope_poly : ComputableInPolyTime (fun p : State × Literal Nat => envelope p.1 p.2) Inputs F := by
  let old := source_poly.comp ((fst S L).snd'.prod (snd S L))
  let summary := Cofactor.AffineHorn.asCNF_poly.comp (AffineWidthTwo.consequences_poly.comp background_poly)
  exact listAppend' old summary

attribute [local irreducible] envelope PortSymmetry.Repair.retained rowTable PortSymmetry.scope in
theorem catalogue_for_poly : ComputableInPolyTime (fun p : State × Literal Nat => catalogueFor p.1 p.2)
    Inputs (encList D) := by
  let pair := (fst S L).snd'.prod (snd S L)
  let o := GuardImplicationTable.build_poly.comp envelope_poly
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

attribute [local irreducible] catalogueFor emit PortSymmetry.Repair.Homogeneous.directions in
theorem compile_for_poly : ComputableInPolyTime (fun p : State × Literal Nat => compileFor p.1 p.2)
    Inputs S := by
  let reports := (map emit_poly).comp catalogue_for_poly
  let aff := (flatten E).comp ((map (fst G F)).comp reports)
  let ordinary := (flatten R).comp ((map (snd G F)).comp reports)
  let kernel := directions_poly.comp (fst S L).fst'
  let pin := encAffineEquation_mk_polyTime N (cons' (snd S L).fst' (const [])) (const true)
  exact (cons' pin (listAppend' kernel aff)).prod ordinary

attribute [local irreducible] compileFor ShortRepair.decideState in
theorem mask_poly : ComputableInPolyTime (fun p : State × Literal Nat => mask p.1 p.2) Inputs Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (ShortRepair.decideState_poly.comp compile_for_poly) (const none)

#print axioms envelope_poly
#print axioms compile_for_poly
#print axioms mask_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.SourceEnvelope
