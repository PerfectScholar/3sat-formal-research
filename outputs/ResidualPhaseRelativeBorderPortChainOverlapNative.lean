import ResidualPhaseRelativeBorderPortChainOverlap

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable computableInPolyTime_tableArity computableInPolyTime_tableRows)

private abbrev B := encBool
private abbrev V := encNat
private abbrev W := encList B
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev O := encOption B
private abbrev Probe := Constraint Table Nat × (List Bool × Constraint Table Nat)
private abbrev Q := encPair C (encPair W C)
private abbrev Both := encPair Q W

set_option maxHeartbeats 1450000

private theorem read_poly : ComputableInPolyTime
    (fun p : (Constraint Table Nat × List Bool) × Nat => read p.1.1 p.1.2 p.2)
    (encPair (encPair C W) V) B := by
  let ctx := fst (encPair C W) V
  have names : ComputableInPolyTime nameFormula (encList V) encCNF :=
    map (cons' (id'.prod (const true)) (const []))
  have query := ((names.comp (encConstraint_scope_polyTime ctx.fst')).prod
    (listToBits.comp ctx.snd')).prod (snd (encPair C W) V)
  exact SAT.computableInPolyTime_assignment.comp query

theorem agree_poly : ComputableInPolyTime (fun p : Probe × List Bool => agree p.1.1 p.1.2.1 p.1.2.2 p.2)
    Both B := by
  let ctx := fst Both V
  let var := snd Both V
  let left := ctx.fst'.fst'
  let right := ctx.fst'.snd'.snd'
  have cBit := read_poly.comp ((left.prod ctx.fst'.snd'.fst').prod var)
  have dBit := read_poly.comp ((right.prod ctx.snd').prod var)
  have covered := contains (encConstraint_scope_polyTime left) var
  exact allWithInput
    (test := fun (p : Probe × List Bool) v =>
      !p.1.1.scope.contains v || (read p.1.1 p.1.2.1 v == read p.1.2.2 p.2 v))
    (encConstraint_scope_polyTime (fst Q W).snd'.snd')
    (bool_or' (bool_not.comp covered) (beq cBit dBit))

attribute [local irreducible] agree

theorem supported_poly : ComputableInPolyTime (fun p : Probe => supported p.1 p.2.1 p.2.2) Q B :=
  anyWithInput (test := fun (p : Probe) z => agree p.1 p.2.1 p.2.2 z)
    (computableInPolyTime_tableRows.comp (encConstraint_rel_polyTime (id' (encIn := Q)).snd'.snd')) agree_poly

attribute [local irreducible] supported

private theorem refineTable_poly : ComputableInPolyTime (fun p : Tables × Constraint Table Nat => refineTable p.1 p.2)
    (encPair E C) C := by
  let input := encPair E C
  let ctx := fst input W
  let rel := encConstraint_rel_polyTime (snd E C)
  let pair := encPair input W
  let outer := fst pair C
  have support := supported_poly.comp (outer.fst'.snd'.prod (outer.snd'.prod (snd pair C)))
  have every := allWithInput
    (test := fun (p : (Tables × Constraint Table Nat) × List Bool) t => supported p.1.2 p.2 t)
    ctx.fst' support
  have filtered := filterWithInput
    (test := fun (p : Tables × Constraint Table Nat) w => p.1.all (supported p.2 w))
    (computableInPolyTime_tableRows.comp rel) every
  have fields := (computableInPolyTime_tableArity.comp rel).prod filtered
  have table : ComputableInPolyTime (fun p : Tables × Constraint Table Nat => (refineTable p.1 p.2).rel)
      input encTable := fields.of_enc_eq (fun _ => rfl)
  exact encConstraint_mk_polyTime table (encConstraint_scope_polyTime (snd E C))

theorem refine_poly : ComputableInPolyTime refine E E := mapWith refineTable_poly id' id'

attribute [local irreducible] refine

theorem close_poly : ComputableInPolyTime close E E :=
  (iterate_spec MixedClosure.volume_poly id' refine_poly (fun f _ g => (E g).length≤(E f).length)
    (fun _ => le_rfl) (fun _ _ g _ h => (MixedClosure.below_bits (refine_below g)).trans h)
    PolyBounded.self (fun _ _ _ _ h => h)).1

attribute [local irreducible] close MixedClosure.close MixedClosure.inspect

theorem decideTables_poly : ComputableInPolyTime decideTables E O :=
  MixedClosure.inspect_poly.comp (MixedClosure.close_poly.comp close_poly)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap
