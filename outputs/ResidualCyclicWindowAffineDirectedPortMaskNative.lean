import ResidualCyclicWindowAffineDirectedPortMaskRepair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask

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

private theorem affineTable_poly : ComputableInPolyTime affineTable T B :=
  ComputableInPolyTime.of_finite _

private theorem equationsFor_poly : ComputableInPolyTime equationsFor T (encList Law) :=
  ComputableInPolyTime.of_finite _

private theorem rejected_poly :
    ComputableInPolyTime (fun t : Table => PortSymmetry.words.filter fun m => !PortSymmetry.get t m)
      T (encList P) :=
  ComputableInPolyTime.of_finite _

private theorem emitEquation_poly :
    ComputableInPolyTime (fun p : Scope × (Bits × Bool) => emitEquation p.1 p.2) (encPair K Law) E := by
  let bits := (snd K Law).fst'
  let s := fst K Law
  let left := bits.fst'.ite (cons' s.fst' (const (encOut := encList N) [])) (const [])
  let right := bits.snd'.ite (cons' s.snd' (const (encOut := encList N) [])) (const [])
  exact encAffineEquation_mk_polyTime N (listAppend' left right) (snd K Law).snd'

attribute [local irreducible] affineTable equationsFor emitEquation denyWord in
theorem emit_poly : ComputableInPolyTime emit D S := by
  let t := snd K T
  let law := fst D Law
  let affine := mapWithInput (f := fun (p : Entry) e => emitEquation p.1 e)
    (equationsFor_poly.comp t) (emitEquation_poly.comp (law.fst'.prod (snd D Law)))
  let clause := fst D P
  let ordinary := mapWithInput (f := fun (p : Entry) m => denyWord p.1 m)
    (rejected_poly.comp t) (denyWord_poly.comp (clause.fst'.prod (snd D P)))
  exact (affineTable_poly.comp t).ite (affine.prod (const (encOut := F) []))
    ((const (encOut := G) []).prod ordinary)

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

attribute [local irreducible] source PortSymmetry.Repair.retained rowTable PortSymmetry.scope in
theorem catalogue_poly : ComputableInPolyTime (fun p : State × Literal Nat => catalogue p.1 p.2)
    Inputs (encList D) := by
  let pair := (fst S L).snd'.prod (snd S L)
  let o := GuardImplicationTable.build_poly.comp (source_poly.comp pair)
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

attribute [local irreducible] catalogue emit PortSymmetry.Repair.Homogeneous.directions in
theorem compile_poly : ComputableInPolyTime (fun p : State × Literal Nat => compile p.1 p.2)
    Inputs S := by
  let reports := (map emit_poly).comp catalogue_poly
  let aff := (flatten E).comp ((map (fst G F)).comp reports)
  let ordinary := (flatten R).comp ((map (snd G F)).comp reports)
  let kernel := directions_poly.comp (fst S L).fst'
  let pin := encAffineEquation_mk_polyTime N (cons' (snd S L).fst' (const [])) (const true)
  exact (cons' pin (listAppend' kernel aff)).prod ordinary

attribute [local irreducible] RegionalFeedback.decideState XORSAT.solve in
private theorem inspect_poly : ComputableInPolyTime inspect S Out := by
  let rows := snd G F
  let solve := XORSAT.computableInPolyTime_solve.comp (fst G F)
  exact ((listIsEmpty' R).comp rows).ite ((optionSome B).comp solve) RegionalFeedback.decideState_poly

attribute [local irreducible] compile inspect in
theorem tryMask_poly : ComputableInPolyTime (fun p : State × Literal Nat => tryMask p.1 p.2) Inputs Out :=
  ((computableInPolyTime_all_length_le 2).comp (fst S L).snd').ite
    (inspect_poly.comp compile_poly) (const none)

attribute [local irreducible] tryMask in
private theorem select_poly : ComputableInPolyTime select S (encOption L) := by
  let bank := ((AutarkyProfile.dedup_poly L).comp (flatten L)).comp (snd G F)
  exact findWithInput (test := fun (s : State) l => tryMask s l == some true)
    bank (beq tryMask_poly (const (encOut := Out) (some true)))

attribute [local irreducible] PortSymmetry.Repair.retained in
private theorem pinAt_poly : ComputableInPolyTime (fun p : State × Literal Nat => PortSymmetry.Repair.pinAt p.1 p.2)
    Inputs S := by
  let s := fst S L
  let l := snd S L
  let pin := encAffineEquation_mk_polyTime N (cons' l.fst' (const [])) l.snd'
  exact (cons' pin s.fst').prod (retained_poly.comp (s.snd'.prod l))

attribute [local irreducible] select PortSymmetry.Repair.pinAt in
theorem reduce_poly : ComputableInPolyTime reduce S S :=
  optionElimWithInput (body := PortSymmetry.Repair.pinAt) select_poly id' pinAt_poly

attribute [local irreducible] reduce PortSymmetry.Repair.decideState in
theorem decideState_poly : ComputableInPolyTime decideState S Out :=
  PortSymmetry.Repair.decideState_poly.comp reduce_poly

#print axioms emit_poly
#print axioms catalogue_poly
#print axioms compile_poly
#print axioms tryMask_poly
#print axioms decideState_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask
