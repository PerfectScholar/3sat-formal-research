import ResidualFourCubeContext
import ResidualPhaseBinaryAffineNative

namespace CanonicalResidual.FourCube.Context

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
abbrev encQuery := encPair C FourCube.encQuad
private abbrev D := encPair C (encPair R C)
private abbrev Q := FourCube.encQuad

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem blockedTrial_poly : ComputableInPolyTime (fun p : Trial => BinaryAffine.blocked p.1 p.2.1) D B :=
  BinaryAffine.blocked_poly.comp ((fst C (encPair R C)).prod (snd C (encPair R C)).fst')

theorem escape_poly (fuel : Nat) : ComputableInPolyTime (escape fuel) D B := by
  let todo := (snd C (encPair R C)).snd'
  have empty := (listIsEmpty' R).comp todo
  induction fuel with
  | zero =>
    apply (blockedTrial_poly.ite (const false) empty).of_enc_eq
    intro p
    rcases p with ⟨table,pins,ts⟩
    cases ts <;> cases h : BinaryAffine.blocked table pins <;> simp [escape,h]
  | succ k ih =>
    let data := fst D L
    let t := data.fst'
    let pins := cons' (flip_poly.comp (snd D L)) data.snd'.fst'
    let more := (listTail R).comp data.snd'.snd'
    have step := ih.comp (t.prod (pins.prod more))
    have current := listHeadDWithInput todo (const (encOut := R) [])
    have choose := anyWithInput (test := fun (p : Trial) l =>
      escape k (p.1,Unate.flip l::p.2.1,p.2.2.tail)) current step
    apply (blockedTrial_poly.ite (const false) (empty.ite (const true) choose)).of_enc_eq
    intro p
    rcases p with ⟨table,pins,ts⟩
    cases ts <;> cases h : BinaryAffine.blocked table pins <;> simp [escape,h]

private theorem terms_poly : ComputableInPolyTime terms Q C := by
  let input := id' (encIn := Q)
  exact cons' input.fst' (cons' input.snd'.fst'
    (cons' input.snd'.snd'.fst' (cons' input.snd'.snd'.snd' (const []))))

theorem alphabet_poly : ComputableInPolyTime alphabet encQuery R :=
  BinaryAffine.boundary_poly.comp (listAppend' (fst C Q) (terms_poly.comp (snd C Q)))

private theorem accepted_poly : ComputableInPolyTime (fun p : (CNF Nat × Quad) × Clause Nat => accepted p.1 p.2)
    (encPair encQuery R) B := by
  let I := encPair encQuery R
  let p := fst I R
  let table := p.fst'.fst'
  let t := snd I R
  let denied := (map flip_poly).comp p.snd'
  let check := BinaryAffine.blocked_poly.comp (table.prod (listAppend' t denied))
  exact allWithInput (test := fun (q : (CNF Nat × Quad) × Clause Nat) t =>
    BinaryAffine.blocked q.1.1 (t ++ q.2.map Unate.flip)) (terms_poly.comp (fst encQuery R).snd') check

theorem summary_poly : ComputableInPolyTime summary encQuery C := by
  let A := encPair encQuery C
  have candidates := (ConsequenceClosure.shortWords_poly L 2).comp (alphabet_poly.comp (fst encQuery C))
  let context := fst A R
  let args := (context.snd'.prod context.fst'.snd').prod (snd A R)
  have filter' := filterWithInput (test := fun (p : Query × CNF Nat) r => accepted (p.2,p.1.2) r)
    candidates (accepted_poly.comp args)
  have table := BinaryAffine.summary_poly.comp ((fst C Q).prod alphabet_poly)
  exact filter'.comp (id'.prod table)

private theorem finish_poly : ComputableInPolyTime finish encQuery (encOption C) := by
  let table := fst C Q
  let rows := terms_poly.comp (snd C Q)
  have test := (escape_poly 4).comp (table.prod ((const (encOut := R) []).prod rows))
  exact test.ite (const none) ((optionSome C).comp table)

theorem synth_poly : ComputableInPolyTime synth encQuery (encOption C) := by
  have good := (computableInPolyTime_all_length_le 2).comp (fst C Q)
  exact good.ite (finish_poly.comp (summary_poly.prod (snd C Q))) (const none)

end CanonicalResidual.FourCube.Context
