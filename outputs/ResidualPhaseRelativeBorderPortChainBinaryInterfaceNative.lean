import ResidualPhaseRelativeBorderPortChainBinaryInterface

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryInterface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableArity computableInPolyTime_tableRows)

private abbrev V := encNat
private abbrev B := encBool
private abbrev L := encPair V B
private abbrev D := encList V
private abbrev W := encList B
private abbrev O := encOption B
private abbrev F := encCNF
private abbrev E := encodeTables
private abbrev C := encConstraint encTable V
private abbrev P := encPair F E

set_option maxHeartbeats 1450000

private theorem signedNames_poly : ComputableInPolyTime ConsequenceClosure.signedNames D (encList L) := by
  let v := snd D V
  have falseLit := v.prod (const (encOut := B) false)
  have trueLit := v.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
    (cons' falseLit (cons' trueLit (const [])))

theorem exterior_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => exterior p.1 p.2)
    (encPair F D) F :=
  PhaseSubclause.table_poly.comp ((signedNames_poly.comp (snd F D)).prod (fst F D))

theorem hard_poly : ComputableInPolyTime hard E E :=
  filter (bool_not.comp BinaryExact.exactTable_poly)

theorem interface_poly : ComputableInPolyTime interface E D := by
  have names := CNF.computableInPolyTime_distinctVars V
  have shadow := Cslib.Complexity.CSP.computableInPolyTime_varCNF encTable V
  exact names.comp (shadow.comp hard_poly)

attribute [local irreducible] exterior interface

theorem boundary_poly : ComputableInPolyTime boundary E F := by
  have input : ComputableInPolyTime (fun f : Tables => (ProjectedPins.shadow f,interface f))
      E (encPair F D) := ProjectedPins.shadow_poly.prod interface_poly
  exact (exterior_poly.comp input).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ProjectedPins.viable

theorem trimRow_poly : ComputableInPolyTime
    (fun p : CNF Nat × Constraint Table Nat × List Bool => trimRow p.1 p.2.1 p.2.2)
    (encPair F (encPair C W)) B := by
  let input := encPair F (encPair C W)
  let data := id' (encIn := input)
  have names := encConstraint_scope_polyTime data.snd'.fst'
  have pins : ComputableInPolyTime
      (fun p : CNF Nat × Constraint Table Nat × List Bool => p.2.1.scope.zip p.2.2)
      input ProjectedPins.encPins := (ComputableInPolyTime.zip V B).comp (names.prod data.snd'.snd')
  have inputPins : ComputableInPolyTime
      (fun p : CNF Nat × Constraint Table Nat × List Bool => (p.1,p.2.1.scope.zip p.2.2))
      input (encPair F ProjectedPins.encPins) := data.fst'.prod pins
  exact (ProjectedPins.viable_poly.comp inputPins).of_enc_eq (fun _ => rfl)

attribute [local irreducible] trimRow

theorem trimTable_poly : ComputableInPolyTime (fun p : CNF Nat × Constraint Table Nat => trimTable p.1 p.2)
    (encPair F C) C := by
  let q := encPair F C
  let source := snd F C
  let rel := encConstraint_rel_polyTime source
  let params := fst q W
  have check := trimRow_poly.comp (params.fst'.prod (params.snd'.prod (snd q W)))
  have old := computableInPolyTime_tableRows.comp rel
  have kept := filterWithInput (test := fun (p : CNF Nat × Constraint Table Nat) w => trimRow p.1 p.2 w) old check
  have fields := (computableInPolyTime_tableArity.comp rel).prod kept
  have table : ComputableInPolyTime (fun p : CNF Nat × Constraint Table Nat => (trimTable p.1 p.2).rel)
      q encTable := fields.of_enc_eq (fun _ => rfl)
  exact encConstraint_mk_polyTime table (encConstraint_scope_polyTime source)

theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × Tables => trim p.1 p.2) P E :=
  mapWith trimTable_poly (fst F E) (snd F E)

attribute [local irreducible] boundary hard trim

theorem prepare_poly : ComputableInPolyTime prepare E P := by
  have packed : ComputableInPolyTime (fun f : Tables => (boundary f,hard f)) E P :=
    boundary_poly.prod hard_poly
  have update : ComputableInPolyTime (fun p : Prepared => (p.1,trim p.1 p.2)) P P :=
    (fst F E).prod trim_poly
  exact (update.comp packed).of_enc_eq (fun _ => rfl)

private theorem hasEmpty_poly : ComputableInPolyTime hasEmpty E B := by
  have rows := computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (id' (encIn := C)))
  have noRows := (listIsEmpty' W).comp rows
  exact anyWithInput (test := fun (_ : Tables) c => c.rel.rows.isEmpty) id'
    (noRows.comp (snd E C))

theorem screen_poly : ComputableInPolyTime screen P O := by
  have residue := snd F E
  have clauses := listAppend' (fst F E) (ProjectedPins.shadow_poly.comp residue)
  have refute := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp clauses)
  have ready := BinaryExact.ready_poly.comp residue
  exact (hasEmpty_poly.comp residue).ite (const (some false))
    (refute.ite (const (some false)) (ready.ite (const (some true)) (const none)))

attribute [local irreducible] prepare screen

theorem direct_poly : ComputableInPolyTime direct E O :=
  screen_poly.comp prepare_poly

attribute [local irreducible] direct BinaryExact.direct BinaryExact.fallback

theorem onMiss_poly : ComputableInPolyTime onMiss E O := by
  have found := (optionSome B).comp (snd E B)
  exact direct_poly.optionElimWithInput (body := fun _ b => some b) BinaryExact.fallback_poly found

theorem decideTables_poly : ComputableInPolyTime decideTables E O := by
  have found := (optionSome B).comp (snd E B)
  exact BinaryExact.direct_poly.optionElimWithInput (body := fun _ b => some b) onMiss_poly found

theorem solve_poly : ComputableInPolyTime solve encodeNet O :=
  narrow_poly.ite (decideTables_poly.comp BinaryExact.unlifted_poly) (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BinaryInterface
