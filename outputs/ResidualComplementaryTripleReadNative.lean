import ResidualComplementaryTripleProject

/-! Bit-polynomial primitives for reading a candidate private triple. -/
namespace CanonicalResidual.ComplementaryTriple

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encLit := BatchBinary.encLit
abbrev encRow := BatchBinary.encRow
abbrev encAnchor := encPair encLit (encPair encLit encLit)
abbrev encInner := encPair encLit encLit
abbrev encLink := encPair encLit encInner
abbrev encInput := encPair encAnchor encCNF
abbrev encAtRow := encPair encAnchor encRow
private abbrev encAtLit := encPair encAnchor encLit

theorem headRow_poly : ComputableInPolyTime headRow encAnchor encRow := by
  let k := id' (encIn := encAnchor)
  exact cons' k.fst' (cons' k.snd'.fst' (cons' k.snd'.snd' (const [])))

theorem flip_poly : ComputableInPolyTime flip encLit encLit :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem distinct_poly : ComputableInPolyTime distinct encAnchor encBool := by
  let k := id' (encIn := encAnchor)
  have a := k.fst'.fst'
  have b := k.snd'.fst'.fst'
  have c := k.snd'.snd'.fst'
  have different (u v : Anchor → Nat) (hu : ComputableInPolyTime u encAnchor encNat)
      (hv : ComputableInPolyTime v encAnchor encNat) := bool_not.comp (beq hu hv)
  exact bool_and' (bool_and' (different _ _ a b) (different _ _ a c)) (different _ _ b c)

theorem privateName_poly : ComputableInPolyTime (fun p : Anchor × Nat => privateName p.1 p.2)
    (encPair encAnchor encNat) encBool := by
  have keys := (ComputableInPolyTime.map (fst encNat encBool)).comp (headRow_poly.comp (fst encAnchor encNat))
  exact contains keys (snd encAnchor encNat)

private theorem privateLit_poly : ComputableInPolyTime (fun p : Anchor × Literal Nat => privateName p.1 p.2.1) encAtLit encBool :=
  privateName_poly.comp ((fst encAnchor encLit).prod (snd encAnchor encLit).fst')

private theorem scanLit_poly : ComputableInPolyTime (fun p : (Anchor × Clause Nat) × Literal Nat => privateName p.1.1 p.2.1)
    (encPair encAtRow encLit) encBool := by
  have run := privateLit_poly.comp ((fst encAtRow encLit).fst'.prod (snd encAtRow encLit))
  exact run.of_enc_eq (fun _ => rfl)

private theorem innerLits_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => innerLits p.1 p.2) encAtRow encRow :=
  filterWithInput (test := fun (p : Anchor × Clause Nat) (l : Literal Nat) => privateName p.1 l.1) (snd encAnchor encRow) scanLit_poly

private theorem outerLits_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => outerLits p.1 p.2) encAtRow encRow :=
  filterWithInput (test := fun (p : Anchor × Clause Nat) (l : Literal Nat) => !privateName p.1 l.1) (snd encAnchor encRow) (bool_not.comp scanLit_poly)

theorem touches_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => touches p.1 p.2) encAtRow encBool :=
  anyWithInput (test := fun (p : Anchor × Clause Nat) (l : Literal Nat) => privateName p.1 l.1) (snd encAnchor encRow) scanLit_poly

theorem sealed_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => sealed p.1 p.2) encAtRow encBool :=
  allWithInput (test := fun (p : Anchor × Clause Nat) (l : Literal Nat) => privateName p.1 l.1) (snd encAnchor encRow) scanLit_poly

private theorem normalize_poly : ComputableInPolyTime (fun p : Anchor × Literal Nat => normalize p.1 p.2) encAtLit encLit := by
  let a := fst encAnchor encLit
  let l := snd encAnchor encLit
  have first := beq l.fst' a.fst'.fst'
  have second := beq l.fst' a.snd'.fst'.fst'
  have label := (const (encOut := encNat) 0).prod (beq l.snd' a.fst'.snd')
  have label' := (const (encOut := encNat) 1).prod (beq l.snd' a.snd'.fst'.snd')
  have label'' := (const (encOut := encNat) 2).prod (beq l.snd' a.snd'.snd'.snd')
  exact first.ite label (second.ite label' label'')

theorem getLit_poly (j : Nat) : ComputableInPolyTime (fun r => getLit r j) encRow encLit :=
  listGetDWithInput id' (const (encOut := encUnary) j) ((0,false) : Literal Nat)

theorem getRow_poly (j : Nat) : ComputableInPolyTime (fun f => getRow f j) encCNF encRow :=
  listGetDWithInput id' (const (encOut := encUnary) j) ([] : Clause Nat)

theorem anchorOf_poly : ComputableInPolyTime anchorOf encRow encAnchor :=
  (getLit_poly 0).prod ((getLit_poly 1).prod (getLit_poly 2))

theorem readLink_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => readLink p.1 p.2) encAtRow encLink := by
  have outside := (getLit_poly 0).comp outerLits_poly
  have mark (i : Nat) := normalize_poly.comp ((fst encAnchor encRow).prod ((getLit_poly i).comp innerLits_poly))
  have built := outside.prod ((mark 0).prod (mark 1))
  exact built.of_enc_eq (fun _ => rfl)

theorem linkOK_poly : ComputableInPolyTime (fun p : Anchor × Clause Nat => linkOK p.1 p.2) encAtRow encBool := by
  have inside := decide_eq' ((length_list encLit).comp innerLits_poly) (const (encOut := encUnary) 2)
  have outside := decide_eq' ((length_list encLit).comp outerLits_poly) (const (encOut := encUnary) 1)
  have different := bool_not.comp (beq readLink_poly.snd'.fst'.fst' readLink_poly.snd'.snd'.fst')
  have built := bool_and' (bool_and' inside outside) different
  exact built.of_enc_eq (fun _ => rfl)

private theorem included_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains)
    (encPair encRow encRow) encBool := by
  let p := encPair encRow encRow
  let row := (fst p encLit).snd'
  let item := snd p encLit
  exact allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l)
    (fst encRow encRow) (contains row item)

theorem sameRow_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => sameRow p.1 p.2)
    (encPair encRow encRow) encBool :=
  bool_and' included_poly (included_poly.comp ((snd encRow encRow).prod (fst encRow encRow)))

theorem computableInPolyTime_innerLits : ComputableInPolyTime (fun p : Anchor × Clause Nat => innerLits p.1 p.2)
    encAtRow encRow := innerLits_poly

theorem computableInPolyTime_outerLits : ComputableInPolyTime (fun p : Anchor × Clause Nat => outerLits p.1 p.2)
    encAtRow encRow := outerLits_poly

theorem computableInPolyTime_normalize : ComputableInPolyTime (fun p : Anchor × Literal Nat => normalize p.1 p.2)
    (encPair encAnchor encLit) encLit := normalize_poly

end CanonicalResidual.ComplementaryTriple
