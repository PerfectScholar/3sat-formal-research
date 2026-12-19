import ResidualPhaseRelativeBorderPortChainBinaryExact

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryExact

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableRows computableInPolyTime_tableSem)
open ProjectedPins (Place shadow_poly seen_poly)

private abbrev V := encNat
private abbrev B := encBool
private abbrev W := encList B
private abbrev O := encOption B
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev I := encPair V encUnary
private abbrev Q := encPair C W

set_option maxHeartbeats 1400000

theorem pairSeen_poly : ComputableInPolyTime
    (fun p : Constraint Table Nat × List Bool × Place × Place => pairSeen p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair C (encPair W (encPair I I))) B := by
  let p := id' (encIn := encPair C (encPair W (encPair I I)))
  let w := p.snd'.fst'
  let i := p.snd'.snd'.fst'
  let j := p.snd'.snd'.snd'
  have bits := (listGetDWithInput w i.snd' false).prod (listGetDWithInput w j.snd' false)
  exact seen_poly.comp (p.fst'.prod (i.prod (j.prod bits)))

attribute [local irreducible] pairSeen

theorem compatible_poly : ComputableInPolyTime
    (fun p : Constraint Table Nat × List Bool => compatible p.1 p.2) Q B := by
  let ctx := encPair Q I
  let left := fst ctx I
  let right := snd ctx I
  have indexed : ComputableInPolyTime (fun c : Constraint Table Nat => c.scope.zipIdx) C (encList I) :=
    (zipIdx V).comp (encConstraint_scope_polyTime id')
  have check : ComputableInPolyTime
      (fun p : ((Constraint Table Nat × List Bool) × Place) × Place =>
        pairSeen p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair ctx I) B :=
    pairSeen_poly.comp (left.fst'.fst'.prod (left.fst'.snd'.prod (left.snd'.prod right)))
  have scan : ComputableInPolyTime
      (fun p : (Constraint Table Nat × List Bool) × Place =>
        p.1.1.scope.zipIdx.all (pairSeen p.1.1 p.1.2 p.2)) ctx B :=
    allWithInput (test := fun (p : (Constraint Table Nat × List Bool) × Place) j =>
      pairSeen p.1.1 p.1.2 p.2 j) (indexed.comp (fst Q I).fst') check
  exact allWithInput (test := fun (p : Constraint Table Nat × List Bool) i =>
    p.1.scope.zipIdx.all (pairSeen p.1 p.2 i)) (indexed.comp (fst C W)) scan

attribute [local irreducible] compatible

theorem exactTable_poly : ComputableInPolyTime exactTable C B := by
  let names := encConstraint_scope_polyTime (id' (encIn := C))
  have words := choices_poly.comp ((length_list V).comp names)
  have actual := computableInPolyTime_tableSem.comp
    ((encConstraint_rel_polyTime (fst C W)).prod (snd C W))
  have check := bool_or' (bool_not.comp compatible_poly) actual
  exact allWithInput (test := fun (c : Constraint Table Nat) w => !compatible c w || c.rel.sem w) words check

theorem ready_poly : ComputableInPolyTime ready E B :=
  allWithInput (test := fun (_ : Tables) c => exactTable c) id'
    (exactTable_poly.comp (snd E C))

private theorem hasEmpty_poly : ComputableInPolyTime hasEmpty E B := by
  have rows := computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (id' (encIn := C)))
  have noRows := (listIsEmpty' W).comp rows
  exact anyWithInput (test := fun (_ : Tables) c => c.rel.rows.isEmpty) id'
    (noRows.comp (snd E C))

theorem direct_poly : ComputableInPolyTime direct E O := by
  have refute := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp shadow_poly)
  exact hasEmpty_poly.ite (const (some false))
    (refute.ite (const (some false)) (ready_poly.ite (const (some true)) (const none)))

theorem fallback_poly : ComputableInPolyTime fallback E O :=
  ((capCheck_poly.comp ParityLift.lift_poly).ite
    (ProjectedPins.runParts_poly.comp ParityLift.lift_poly) (const none))

attribute [local irreducible] direct fallback

theorem decideTables_poly : ComputableInPolyTime decideTables E O := by
  have found := (optionSome B).comp (snd E B)
  have code := direct_poly.optionElimWithInput (body := fun _ b => some b) fallback_poly found
  exact code.of_enc_eq (fun f => by cases hit : direct f <;> simp [decideTables,hit])

theorem unlifted_poly : ComputableInPolyTime unlifted encodeNet E :=
  Support.normalize_poly.comp tables_poly

theorem solve_poly : ComputableInPolyTime solve encodeNet O :=
  narrow_poly.ite (decideTables_poly.comp unlifted_poly) (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryExact
