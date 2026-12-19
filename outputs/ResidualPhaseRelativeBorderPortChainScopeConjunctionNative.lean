import ResidualPhaseRelativeBorderPortChainScopeConjunction

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ScopeConjunction

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableArity computableInPolyTime_tableRows
  computableInPolyTime_tableSem)

private abbrev V := encNat
private abbrev B := encBool
private abbrev W := encList B
private abbrev D := encList V
private abbrev O := encOption B
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev Q := encPair C (encPair W C)

set_option maxHeartbeats 1400000

private theorem formula_poly : ComputableInPolyTime nameFormula D encCNF :=
  map (cons' (id'.prod (const true)) (const []))

theorem check_poly : ComputableInPolyTime
    (fun p : Constraint Table Nat × List Bool × Constraint Table Nat => check p.1 p.2.1 p.2.2) Q B := by
  let data := id' (encIn := Q)
  let source := encConstraint_scope_polyTime data.fst'
  let target := encConstraint_scope_polyTime data.snd'.snd'
  let ctx := fst Q V
  let symbol := snd Q V
  have covered : ComputableInPolyTime
      (fun p : Constraint Table Nat × List Bool × Constraint Table Nat =>
        p.2.2.scope.all p.1.scope.contains) Q B :=
    allWithInput (test := fun (p : Constraint Table Nat × List Bool × Constraint Table Nat) v =>
      p.1.scope.contains v) target (contains (source.comp ctx) symbol)
  have formula := (formula_poly.comp source).comp ctx
  have word := listToBits.comp ctx.snd'.fst'
  have value := SAT.computableInPolyTime_assignment.comp ((formula.prod word).prod symbol)
  have read : ComputableInPolyTime (fun p : Constraint Table Nat × List Bool × Constraint Table Nat =>
      p.2.2.scope.map (SAT.assignment (nameFormula p.1.scope) p.2.1)) Q W :=
    mapWithInput (f := fun (p : Constraint Table Nat × List Bool × Constraint Table Nat) v =>
      SAT.assignment (nameFormula p.1.scope) p.2.1 v) target value
  have checkWord := computableInPolyTime_tableSem.comp ((encConstraint_rel_polyTime data.snd'.snd').prod read)
  exact covered.ite checkWord (const true)

attribute [local irreducible] check

private theorem stays_poly : ComputableInPolyTime
    (fun p : Tables × Constraint Table Nat × List Bool => stays p.1 p.2.1 p.2.2)
    (encPair E (encPair C W)) B := by
  let input := encPair E (encPair C W)
  let ctx := fst input C
  have query := ctx.snd'.fst'.prod (ctx.snd'.snd'.prod (snd input C))
  exact allWithInput (test := fun (p : Tables × Constraint Table Nat × List Bool) d => check p.2.1 p.2.2 d)
    (fst E (encPair C W)) (check_poly.comp query)

attribute [local irreducible] stays

private theorem refineTable_poly : ComputableInPolyTime (fun p : Tables × Constraint Table Nat => refineTable p.1 p.2)
    (encPair E C) C := by
  let input := encPair E C
  let rel := encConstraint_rel_polyTime (snd E C)
  let ctx := fst input W
  have probe := stays_poly.comp (ctx.fst'.prod (ctx.snd'.prod (snd input W)))
  have kept := filterWithInput (test := fun (p : Tables × Constraint Table Nat) w => stays p.1 p.2 w)
    (computableInPolyTime_tableRows.comp rel) probe
  have fields := (computableInPolyTime_tableArity.comp rel).prod kept
  have table : ComputableInPolyTime (fun p : Tables × Constraint Table Nat => (refineTable p.1 p.2).rel)
      input encTable := fields.of_enc_eq (fun _ => rfl)
  exact encConstraint_mk_polyTime table (encConstraint_scope_polyTime (snd E C))

theorem refineTables_poly : ComputableInPolyTime refineTables E E :=
  mapWith refineTable_poly id' id'

attribute [local irreducible] MixedClosure.inspect MixedClosure.close MixedClosure.solve refineTables

theorem decideTables_poly : ComputableInPolyTime decideTables E O :=
  MixedClosure.inspect_poly.comp (MixedClosure.close_poly.comp refineTables_poly)

attribute [local irreducible] decideTables

theorem solve_poly : ComputableInPolyTime solve encodeNet O := by
  have found := (optionSome B).comp (snd encodeNet B)
  have routed := (decideTables_poly.comp BinaryExact.unlifted_poly).optionElimWithInput
    (body := fun _ b => some b) MixedClosure.solve_poly found
  have branch : ComputableInPolyTime (fun net : Network =>
      match decideTables (BinaryExact.unlifted net) with
      | some b => some b
      | none => MixedClosure.solve net) encodeNet O :=
    routed.of_enc_eq (fun net => by cases h : decideTables (BinaryExact.unlifted net) <;> simp [h])
  exact narrow_poly.ite branch (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ScopeConjunction
