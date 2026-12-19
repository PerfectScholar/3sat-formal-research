import ResidualAffineBlockRepair
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (deny_poly)
open PhaseJoin.AffineRows (encEqn Equations)

private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev O := encOption B
private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encEqn
private abbrev P := encPair G V
private abbrev Z := encPair G G
private abbrev Zs := encList Z
private abbrev Q := encPair G Zs

set_option maxHeartbeats 1300000
attribute [local irreducible] XORSAT.solve

theorem homogeneous_poly :
    ComputableInPolyTime (fun p : Equations × Support => homogeneous p.1 p.2) P B := by
  let e := snd P E
  let names := encAffineEquation_vars_polyTime N e
  let mark := contains (fst (encPair P E) N).fst'.snd' (snd (encPair P E) N)
  let bits := mapWithInput (f := fun (p : (Equations × Support) × AffineEquation Nat) v => p.1.2.contains v)
    names mark
  let check := bool_not.comp (ColourApexFold.SignedPairs.sum_bool_poly.comp bits)
  exact allWithInput (test := fun (p : Equations × Support) (e : AffineEquation Nat) => !((e.vars.map p.2.contains).sum))
    (fst G V) check

private theorem touched_poly :
    ComputableInPolyTime (fun p : Support × Clause Nat => touched p.1 p.2) (encPair V R) B := by
  let arg := encPair V R
  let b := fst arg L
  let l := snd arg L
  exact anyWithInput (test := fun (p : Support × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd V R) (contains b.fst' l.fst')

private theorem inside_poly :
    ComputableInPolyTime (fun p : Support × CNF Nat => inside p.1 p.2) (encPair V C) C :=
  filterWithInput (test := fun (p : Support × CNF Nat) r => touched p.1 r)
    (snd V C) (touched_poly.comp ((fst (encPair V C) R).fst'.prod (snd (encPair V C) R)))

private theorem outside_poly :
    ComputableInPolyTime (fun p : Support × CNF Nat => outside p.1 p.2) (encPair V C) C :=
  filterWithInput (test := fun (p : Support × CNF Nat) r => !(touched p.1 r)) (snd V C)
    (bool_not.comp (touched_poly.comp ((fst (encPair V C) R).fst'.prod (snd (encPair V C) R))))

theorem turn_row_poly :
    ComputableInPolyTime (fun p : Support × Clause Nat => turnRow p.1 p.2) (encPair V R) R := by
  let arg := encPair V R
  let l := snd arg L
  let h := contains (fst arg L).fst' l.fst'
  let translated := l.fst'.prod (bool_xor.comp (h.prod l.snd'))
  exact mapWithInput (f := fun (p : Support × Clause Nat) (l : Literal Nat) => (l.1,p.1.contains l.1 + l.2))
    (snd V R) translated

private theorem entries_poly :
    ComputableInPolyTime (fun p : Support × CNF Nat => p.2.map (entry p.1)) (encPair V C) Zs := by
  let r := snd (encPair V C) R
  let bits := (fst (encPair V C) R).fst'
  let direct := deny_poly.comp r
  let reverse := deny_poly.comp (turn_row_poly.comp (bits.prod r))
  exact mapWithInput (f := fun (p : Support × CNF Nat) r => entry p.1 r) (snd V C) (direct.prod reverse)

theorem compatible_poly :
    ComputableInPolyTime (fun p : Equations × List Denials => compatible p.1 p.2) Q B := by
  let b := fst (encPair Q Z) Z
  let a := snd (encPair Q Z) Z
  let g := listAppend' (listAppend' b.fst'.fst' b.snd'.fst') a.snd'
  let rejects := bool_not.comp (XORSAT.computableInPolyTime_solve.comp g)
  let sub := allWithInput (test := fun (p : (Equations × List Denials) × Denials) (q : Denials) =>
    !XORSAT.solve (p.1.1 ++ p.2.1 ++ q.2)) (fst Q Z).snd' rejects
  exact allWithInput (test := fun (p : Equations × List Denials) (q : Denials) =>
    p.2.all fun r => !XORSAT.solve (p.1 ++ q.1 ++ r.2)) (snd G Zs) sub

theorem covers_poly :
    ComputableInPolyTime (fun p : (Equations × Support) × CNF Nat => covers p.1.1 p.1.2 p.2)
      (encPair P C) B :=
  compatible_poly.comp ((fst P C).fst'.prod (entries_poly.comp ((fst P C).snd'.prod (snd P C))))

theorem ready_poly :
    ComputableInPolyTime (fun p : State × Support => ready p.1.1 p.1.2 p.2) (encPair M V) B := by
  let g := (fst M V).fst'
  let f := (fst M V).snd'
  let names := snd M V
  let marked := inside_poly.comp (names.prod f)
  let head := fst P C
  let localRows := snd P C
  let hasRows := bool_not.comp ((listIsEmpty' R).comp localRows)
  let hom := homogeneous_poly.comp head
  let all := bool_and' (bool_and' hasRows hom) covers_poly
  exact (all.comp ((g.prod names).prod marked)).of_enc_eq (fun _ => rfl)

theorem candidates_poly : ComputableInPolyTime candidates C (encList V) := by
  let names := CNF.computableInPolyTime_distinctVars N
  let scope := map (fst N B)
  let rows := map scope
  let sparse := PhaseJoin.AffineWidthTwo.supports_poly.comp names
  exact listAppend' sparse (cons' names rows)

theorem step_poly :
    ComputableInPolyTime (fun p : Equations × CNF Nat => step p.1 p.2) M C := by
  let f := snd G C
  let found := findWithInput (test := fun (p : Equations × CNF Nat) ns => ready p.1 p.2 ns)
    (candidates_poly.comp f) ready_poly
  let outer := fst M V
  let remaining := outside_poly.comp ((snd M V).prod outer.snd')
  let finish := Peel.close_poly.comp (outer.fst'.prod remaining)
  exact optionElimWithInput (body := fun (p : Equations × CNF Nat) ns => eraseUsing p.1 p.2 ns)
    found f finish

theorem close_poly : ComputableInPolyTime close M C := by
  let f := snd G C
  let budget := (length_list R).comp f
  exact (iterateWith_spec (step := step) (fst G C) budget f step_poly
    (fun s _ out => out.Sublist s.2)
    (fun _ => List.Sublist.refl _)
    (fun s _ out _ included => (step_sublist s.1 out).trans included)
    f.polyBounded_length
    (fun _ _ _ _ sub => length_encList_sublist R sub)).1

theorem after_pairs_poly : ComputableInPolyTime afterPairs M M :=
  ((fst G C).prod close_poly).comp (PairEquation.close_poly.comp Peel.after_projection_poly)

theorem after_projection_poly : ComputableInPolyTime afterProjection M O := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd G C)
  exact (width.ite (JointHull.decide_prepared_poly.comp after_pairs_poly) (const none)).of_enc_eq (fun _ => rfl)

theorem direct_poly : ComputableInPolyTime direct M O :=
  JointHull.decide_prepared_poly.comp ((fst G C).prod close_poly)

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  let someResult := (optionSome B).comp (snd M B)
  exact (optionElimWithInput (body := fun (_ : State) b => some b) direct_poly after_projection_poly someResult).of_enc_eq
    (fun s => by cases h : direct s <;> simp [attempt,h])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair
