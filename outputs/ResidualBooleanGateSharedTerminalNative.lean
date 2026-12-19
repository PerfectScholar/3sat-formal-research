import ResidualBooleanGateSharedTerminal

namespace CanonicalResidual.BooleanGateRigidity.SharedTerminal

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryMixedRelation (Table Point points encTable encPoint)

set_option maxRecDepth 5500
set_option maxHeartbeats 1700000

private abbrev B := encBool
private abbrev N := encNat
private abbrev Two := encPair B B
private abbrev P := encPoint
private abbrev T := encTable
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev G := encPair (encPair N N) T
private abbrev D := encPair G P
private abbrev Ds := encList D
private abbrev Gs := encList G
private abbrev Ns := encList N
private abbrev E := encAffineEquation N
private abbrev Es := encList E
private abbrev M := encPair Es C

private theorem domain_poly : ComputableInPolyTime (fun q : Table × (Bool × Bool) => domain q.1 q.2.1 q.2.2)
    (encPair T Two) B := by
  let t := fst T Two
  let p := snd T Two
  let off := contains t ((const false).prod p)
  let on := contains t ((const true).prod p)
  exact bool_or' off on

private theorem output_of_poly : ComputableInPolyTime (fun q : Law × (Bool × Bool) => outputOf q.1 q.2.1 q.2.2)
    (encPair P Two) B := by
  let a := fst P Two
  let x := snd P Two
  let chosenL := bool_and' a.fst' x.fst'
  let chosenR := bool_and' a.snd'.fst' x.snd'
  have code := bool_xor.comp ((bool_xor.comp (chosenL.prod chosenR)).prod a.snd'.snd')
  exact code.of_enc_eq (by rintro ⟨⟨l,r,k⟩,x,y⟩; cases l <;> cases r <;> rfl)

theorem fits_poly : ComputableInPolyTime fits (encPair T P) B := by
  let left := fst (encPair T P) P
  let p := snd (encPair T P) P
  let actual := contains left.fst' p
  let admissible := domain_poly.comp (left.fst'.prod p.snd')
  let output := output_of_poly.comp (left.snd'.prod p.snd')
  let predicted := bool_and' admissible (beq p.fst' output)
  have check := beq actual predicted
  exact allWithInput (test := fun (q : Table × Law) p => (q.1.contains p) ==
    (domain q.1 p.2.1 p.2.2 && (p.1 == outputOf q.2 p.2.1 p.2.2))) (const (encOut := T) points) check

theorem infer_poly : ComputableInPolyTime infer T (encOption P) :=
  findWithInput (test := fun (t : Table) p => fits (t,p)) (const (encOut := T) points) fits_poly

private theorem frames_poly : ComputableInPolyTime frames Gs Ds := by
  let routed := optionGetDWithInput (infer_poly.comp (snd (encPair N N) T)) (const (false,false,false))
  exact ComputableInPolyTime.map (id'.prod routed)

private theorem accepts_poly : ComputableInPolyTime accepts D B :=
  fits_poly.comp ((fst G P).snd'.prod (snd G P))

private theorem domain_rows_poly : ComputableInPolyTime domainRows G C := by
  let g := fst G Two
  let x := snd G Two
  have test : ComputableInPolyTime (fun q : Gate × (Bool × Bool) => !domain q.1.2 q.2.1 q.2.2)
      (encPair G Two) B := bool_not.comp (domain_poly.comp (g.snd'.prod x))
  let bad := filterWithInput (test := fun (g : Gate) (p : Bool × Bool) => !domain g.2 p.1 p.2)
    (const (encIn := G) (encOut := encList Two) inputs) test
  let left := g.fst'.fst'.prod (bool_not.comp x.fst')
  let right := g.fst'.snd'.prod (bool_not.comp x.snd')
  have row : ComputableInPolyTime (fun q : Gate × (Bool × Bool) => [(q.1.1.1,!q.2.1),(q.1.1.2,!q.2.2)])
      (encPair G Two) R := cons' left (cons' right (const (encOut := R) []))
  exact mapWithInput (f := fun (g : Gate) (p : Bool × Bool) => [(g.1.1,!p.1),(g.1.2,!p.2)]) bad row

private theorem terms_poly : ComputableInPolyTime terms D Ns := by
  let gate := fst G P
  let law := snd G P
  let unitL := cons' gate.fst'.fst' (const [])
  let unitR := cons' gate.fst'.snd' (const [])
  exact listAppend' (law.fst'.ite unitL (const [])) (law.snd'.fst'.ite unitR (const []))

private theorem agree_row_poly : ComputableInPolyTime agreeRow (encPair D D) E := by
  let l := fst D D
  let r := snd D D
  let labels := listAppend' (terms_poly.comp l) (terms_poly.comp r)
  let rhs := bool_xor.comp (l.snd'.snd'.snd'.prod r.snd'.snd'.snd')
  have build : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
      (encPair Ns B) E := by fun_prop
  exact build.comp (labels.prod rhs)

theorem agreements_poly : ComputableInPolyTime agreements Ds Es := by
  let job := encPair Ds D
  let head := (fst job D).snd'
  let factor := snd job D
  let rest := (listTail D).comp (fst Ds D)
  have each := mapWithInput (f := fun (q : List Routed × Routed) r => agreeRow (q.2,r))
    rest (agree_row_poly.comp (head.prod factor))
  have code := optionElimWithInput (body := fun (q : List Routed) fst => q.tail.map (fun r => agreeRow (fst,r)))
    (ComputableInPolyTime.head? D) (const (encOut := Es) []) each
  exact code.of_enc_eq (fun q => by cases q <;> rfl)

private theorem normalize_poly : ComputableInPolyTime normalize Ds M := by
  have binary : ComputableInPolyTime (fun rs : List Routed => rs.flatMap fun r => domainRows r.1) Ds C :=
    flatMapWithInput (f := fun (_ : List Routed) (r : Routed) => domainRows r.1) (id' (encIn := Ds))
      (domain_rows_poly.comp (snd Ds D).fst')
  unfold normalize
  exact agreements_poly.prod binary

theorem project_poly : ComputableInPolyTime project Gs (encOption M) := by
  let all := allWithInput (test := fun (_ : List Routed) r => accepts r) (id' (encIn := Ds))
    (accepts_poly.comp (snd Ds D))
  let finish := (optionSome M).comp normalize_poly
  exact ((all.ite finish (const none)).comp frames_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.BooleanGateRigidity.SharedTerminal
