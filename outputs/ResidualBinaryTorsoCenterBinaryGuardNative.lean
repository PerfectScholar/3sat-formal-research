import ResidualBinaryTorsoCenterBinaryGuard

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.BinaryGuard

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso
open SeedOverlay.UnitConsequences (rejects_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev T := GuardImplicationTable.encOracle
private abbrev D := encPair C T

set_option maxHeartbeats 700000

private theorem equal_units_poly (b : Bool) : ComputableInPolyTime (fun p => equalUnits p b) E R :=
  cons' ((fst N N).prod (const b (encOut := B))) (cons' ((snd N N).prod (const b (encOut := B))) (const []))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem excludes_equal_poly : ComputableInPolyTime (fun p : Table × Pins => excludesEqual p.1 p.2) (encPair T E) B := by
  let check (b : Bool) := rejects_poly.comp ((fst T E).prod ((equal_units_poly b).comp (snd T E)))
  exact bool_and' (check false) (check true)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem short_row_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => shortRow p.1 p.2) (encPair E R) B := by
  let both := bool_and' (CenterContraction.hit_poly (false,true)) (CenterContraction.hit_poly (true,false))
  let left := unary_le' ((length_list L).comp CenterSelector.remainder_poly) (const 1)
  let plain := unary_le' ((length_list L).comp (snd E R)) (const 2)
  exact CenterContraction.touches_poly.ite (bool_or' both left) plain

theorem all_short_poly : ComputableInPolyTime allShort Q B :=
  allWithInput (test := fun (q : Query) r => shortRow q.2 r) (fst C E)
    (short_row_poly.comp ((fst Q R).snd'.prod (snd Q R)))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem eligible_on_poly : ComputableInPolyTime (fun p : Prepared × Pins => eligibleOn p.1 p.2) (encPair D E) B := by
  let data := fst D E
  let pins := snd D E
  let separate := bool_not.comp (beq pins.fst' pins.snd')
  let forced := excludes_equal_poly.comp (data.snd'.prod pins)
  exact bool_and' (bool_and' separate forced) (all_short_poly.comp (data.fst'.prod pins))

theorem prepare_poly : ComputableInPolyTime prepare C D :=
  id'.prod (GuardImplicationTable.build_poly.comp binary_part_poly)

theorem scan_poly : ComputableInPolyTime scan D (encOption E) :=
  findWithInput (test := eligibleOn) (TwoCut.candidates_poly.comp (fst C T)) eligible_on_poly

theorem binary_select_poly : ComputableInPolyTime binarySelect C (encOption E) :=
  scan_poly.comp prepare_poly

attribute [local irreducible] binarySelect CenterSelector.select ComputableInPolyTime encPair encList in
theorem select_poly : ComputableInPolyTime select C (encOption E) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) p => some p) binary_select_poly CenterSelector.select_poly
    ((optionSome E).comp (snd C E))).of_enc_eq (fun f => by cases h : binarySelect f <;> simp [select,h])

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := CenterSelector.solve_using_poly select_poly

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.BinaryGuard
