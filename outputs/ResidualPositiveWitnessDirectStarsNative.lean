import ResidualPositiveWitnessDirectStars

namespace CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.DirectStars

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Q := Trim.encQuery
private abbrev S := encPair K R
private abbrev E := encPair L L
private abbrev D := encPair N L
private abbrev T := encList D

private theorem ends_poly : ComputableInPolyTime (fun p : Names × Clause Nat => ends p.1 p.2) S E := by
  have front := listHeadDWithInput (snd K R) (const (encOut := L) (0,false))
  have second := listGetDWithInput (snd K R) (const (encOut := encUnary) 1) (0,false)
  exact ((contains (fst K R) front.fst').ite (front.prod second) (second.prod front)).of_enc_eq (fun _ => rfl)

private theorem center_poly : ComputableInPolyTime (fun p : Names × Clause Nat => center p.1 p.2) S B := by
  let l := snd S L
  have every := allWithInput (test := fun p : Names × Clause Nat => fun l => l.2 && p.1.contains l.1)
    (snd K R) (bool_and' l.snd' (contains (fst S L).fst' l.fst'))
  have alive := bool_not.comp ((listIsEmpty' L).comp (snd K R))
  exact (bool_and' alive every).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ends in
private theorem relay_poly : ComputableInPolyTime (fun p : Names × Clause Nat => relay p.1 p.2) S B := by
  let ns := (fst S E).fst'
  let ordered := snd S E
  let v := ordered.fst'
  let w := ordered.snd'
  have two := beq ((length_list L).comp (fst S E).snd') (const 2)
  have guard := bool_and' (bool_not.comp v.snd') (contains ns v.fst')
  have test := bool_and' (bool_and' two guard) (bool_not.comp (contains ns w.fst'))
  have run := test.comp (id'.prod ends_poly)
  exact run.of_enc_eq (fun p => by
    change encBool (relay p.1 p.2) =
      encBool (((p.2.length == 2) && (!((ends p.1 p.2).1.2) && p.1.contains (ends p.1 p.2).1.1)) &&
        !p.1.contains (ends p.1 p.2).2.1)
    simp only [relay,Bool.and_assoc])

attribute [local irreducible] ends in
private theorem link_poly : ComputableInPolyTime (fun p : Names × Clause Nat => linkOf p.1 p.2) S D :=
  (ends_poly.fst'.fst'.prod ends_poly.snd').of_enc_eq (fun _ => rfl)

attribute [local irreducible] center relay in
theorem ready_poly : ComputableInPolyTime ready Q B := by
  let p := (fst Q R).snd'.prod (snd Q R)
  have outside := bool_not.comp (Trim.touches_poly.comp p)
  have both := bool_or' (bool_or' outside (center_poly.comp p)) (relay_poly.comp p)
  exact (allWithInput (fst C K) both).of_enc_eq (fun _ => rfl)

attribute [local irreducible] linkOf relay in
theorem table_poly : ComputableInPolyTime table Q T := by
  let p := (fst Q R).snd'.prod (snd Q R)
  have keep := filterWithInput (test := fun (q : Frame) r => relay q.2 r) (fst C K) (relay_poly.comp p)
  exact (mapWithInput (f := fun (q : Frame) r => linkOf q.2 r) keep (link_poly.comp p)).of_enc_eq (fun _ => rfl)

private theorem read_poly : ComputableInPolyTime (fun p : List Link × Nat => read p.1 p.2) (encPair T N) L := by
  let x := encPair T N
  have lookup := findWithInput (test := fun (p : List Link × Nat) item => item.1 == p.2)
    (fst T N) (beq (snd x D).fst' (fst x D).snd')
  exact (optionGetDWithInput lookup (const (encOut := D) (0,(0,false)))).snd'.of_enc_eq (fun _ => rfl)

attribute [local irreducible] read in
private theorem emit_poly : ComputableInPolyTime (fun p : List Link × Clause Nat => emit p.1 p.2)
    (encPair T R) R := by
  let src := encPair T R
  let args := (fst src L).fst'.prod (snd src L).fst'
  exact ((AutarkyProfile.dedup_poly L).comp
    (mapWithInput (snd T R) (read_poly.comp args))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] center table emit in
theorem direct_poly : ComputableInPolyTime direct Q C := by
  let ctx := encPair Q T
  let p := fst Q T
  let scan := (fst ctx R).fst'.snd'.prod (snd ctx R)
  have centers := filterWithInput (test := fun (p : Frame × List Link) r => center p.1.2 r)
    p.fst' (center_poly.comp scan)
  have one := emit_poly.comp ((fst ctx R).snd'.prod (snd ctx R))
  have emitted := (mapWithInput (f := fun (p : Frame × List Link) r => emit p.2 r) centers one).comp
    (id'.prod table_poly)
  exact (listAppend' Trim.header_poly emitted).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ready direct PositiveWitness.project targets in
theorem select_poly : ComputableInPolyTime select C C :=
  ((ready_poly.ite direct_poly (PositiveWitness.project_poly.comp (fst C K))).comp
    (id'.prod targets_poly)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.TwoTerminal.SignedIncidence.PositiveWitness.DirectStars
