import ResidualAffineClauseRepair

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions)
open ConsequenceClosure (falsifyingEquations affineImplies_poly)

private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev V := encList N
private abbrev M := encPair G C
private abbrev P := encPair G G
private abbrev B := encBool
private abbrev O := encOption B
private abbrev T := encPair P C

set_option maxHeartbeats 1350000
attribute [local irreducible] ConsequenceClosure.affineImplies XORSAT.solve

private theorem directions_poly : ComputableInPolyTime directions G G :=
  map (encAffineEquation_mk_polyTime N (encAffineEquation_vars_polyTime N (id' (encIn := E))) (const false))

private theorem remove_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => remove p.1 p.2) (encPair C R) C := by
  let pair := fst (encPair C R) R
  let q := snd (encPair C R) R
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) d => d != p.2) (fst C R)
    (bool_not.comp (beq q pair.snd'))

private theorem blocks_poly :
    ComputableInPolyTime (fun p : XORSAT.System × Clause Nat => blocks p.1 p.2) (encPair G R) B := by
  let row := snd (encPair G R) L
  let negate : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  let unit : ComputableInPolyTime (fun p : (XORSAT.System × Clause Nat) × Literal Nat => [p.2.negate])
      (encPair (encPair G R) L) R := cons' (negate.comp row) (const [])
  let check : ComputableInPolyTime (fun p : (XORSAT.System × Clause Nat) × Literal Nat =>
      ConsequenceClosure.affineImplies p.1.1 [p.2.negate]) (encPair (encPair G R) L) B :=
    affineImplies_poly.comp ((fst (encPair G R) L).fst'.prod unit)
  exact allWithInput (test := fun (x : XORSAT.System × Clause Nat) (l : Literal Nat) =>
    ConsequenceClosure.affineImplies x.1 [l.negate]) (snd G R) check

private theorem falsifiers_poly : ComputableInPolyTime falsifyingEquations R G :=
  map (encAffineEquation_mk_polyTime N (cons' (fst N B) (const [])) (bool_not.comp (snd N B)))

private theorem fix_names_poly : ComputableInPolyTime fixNames V G :=
  map (encAffineEquation_mk_polyTime N (cons' (id' (encIn := N)) (const [])) (const false))

private theorem flip_poly :
    ComputableInPolyTime (fun x : XORSAT.System × Nat => flip x.1 x.2) (encPair G N) B := by
  let eq := encAffineEquation_mk_polyTime N (cons' (snd G N) (const [])) (const true)
  exact XORSAT.computableInPolyTime_solve.comp (cons' eq (fst G N))

theorem repair_poly :
    ComputableInPolyTime (fun p : (XORSAT.System × CNF Nat) × Clause Nat => repair p.1.1 p.1.2 p.2)
      (encPair M R) B := by
  let X := encPair G R
  let ctx := fst M R
  let names := (CNF.computableInPolyTime_distinctVars N).comp ctx.snd'
  let locked := listAppend' ctx.fst' (fix_names_poly.comp names)
  let scan := anyWithInput (test := fun (x : XORSAT.System × Clause Nat) (l : Literal Nat) => flip x.1 l.1)
    (snd G R) (flip_poly.comp ((fst X L).fst'.prod (snd X L).fst'))
  exact (scan.comp (locked.prod (snd M R))).of_enc_eq (fun _ => rfl)

theorem ready_poly : ComputableInPolyTime (fun p : (Plan × CNF Nat) × Clause Nat => ready p.1.1 p.1.2 p.2)
    (encPair T R) B := by
  let p := fst T R
  let r := snd T R
  let rest := remove_poly.comp (p.snd'.prod r)
  let entailed := affineImplies_poly.comp (p.fst'.fst'.prod r)
  let movable := repair_poly.comp ((p.fst'.snd'.prod rest).prod r)
  let rejection := listAppend' p.fst'.fst' (falsifiers_poly.comp r)
  let test := blocks_poly.comp ((fst M R).fst'.prod (snd M R))
  let redundant := (anyWithInput (test := fun (x : XORSAT.System × CNF Nat) d => blocks x.1 d)
    (snd G C) test).comp (rejection.prod rest)
  exact bool_or' (bool_or' entailed movable) redundant

theorem step_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => step p.1 p.2) T C := by
  let src := snd P C
  let found := findWithInput (test := fun (p : Plan × CNF Nat) r => ready p.1 p.2 r) src ready_poly
  let rest := remove_poly.comp ((fst T R).snd'.prod (snd T R))
  exact optionElimWithInput (body := fun (p : Plan × CNF Nat) r => remove p.2 r) found src rest

theorem close_poly : ComputableInPolyTime close M C := by
  let equations := fst G C
  let data := equations.prod (directions_poly.comp equations)
  let base := snd G C
  let budget := (length_list R).comp base
  have loop := (iterateWith_spec (step := step) data budget base step_poly
    (fun s _ out => out.Sublist s.2)
    (fun _ => List.Sublist.refl _)
    (fun s i out _ kept => (step_sublist (s.1,directions s.1) out).trans kept)
    base.polyBounded_length
    (fun _ _ _ _ h => length_encList_sublist R h)).1
  exact loop

theorem after_projection_poly : ComputableInPolyTime afterProjection M M :=
  ((fst G C).prod close_poly).comp JointHull.prepare_poly

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd G C)
  exact (width.ite (JointHull.decide_prepared_poly.comp after_projection_poly) (const none)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel
