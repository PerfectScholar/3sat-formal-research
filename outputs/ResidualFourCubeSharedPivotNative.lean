import ResidualFourCubeSharedPivot
import ResidualFourCubeGuardedContextNative

namespace CanonicalResidual.FourCube.SharedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := FourCube.encQuad
private abbrev G := Guarded.encQuery
abbrev encInput := encPair G N
private abbrev E := encPair R (encPair C (encPair C Q))
private abbrev O := encOption C

theorem phase_poly (b : Bool) : ComputableInPolyTime (phase b) encInput C := by
  let p := id' (encIn := encInput)
  have branch := (CommonPivot.branch_poly b).comp (p.fst'.snd'.fst'.prod p.snd')
  exact listAppend' p.fst'.fst' branch

theorem tables_poly : ComputableInPolyTime tables encInput E := by
  let p := id' (encIn := encInput)
  have names := Guarded.alphabet_poly.comp p.fst'
  let build (b : Bool) := BinaryAffine.summary_poly.comp ((phase_poly b).prod names)
  exact names.prod ((build false).prod ((build true).prod p.fst'.snd'.snd'))

private theorem accepts_poly : ComputableInPolyTime accepts (encPair E R) B := by
  let p := id' (encIn := encPair E R)
  let w := p.fst'.snd'
  let rest := (const (encOut := C) []).prod w.snd'.snd'
  let a := (Guarded.accepted_poly 0).comp ((w.fst'.prod rest).prod p.snd')
  let b := (Guarded.accepted_poly 0).comp ((w.snd'.fst'.prod rest).prod p.snd')
  exact bool_and' a b

theorem summary_poly : ComputableInPolyTime summary encInput C := by
  have candidates := (ConsequenceClosure.shortWords_poly L 2).comp (fst R (encPair C (encPair C Q)))
  exact (filterWithInput (test := fun p r => accepts (p,r)) candidates accepts_poly).comp tables_poly

private theorem attempt_poly : ComputableInPolyTime attempt encInput O := by
  let p := id' (encIn := G)
  have finish : ComputableInPolyTime Guarded.finish G O :=
    Guarded.witness_poly.ite (const none) ((optionSome C).comp p.fst')
  exact finish.comp (summary_poly.prod (fst G N).snd')

private theorem shape_poly : ComputableInPolyTime shape G B := by
  let p := id' (encIn := G)
  exact bool_and' ((computableInPolyTime_all_length_le 2).comp p.fst')
    ((computableInPolyTime_all_length_le 3).comp p.snd'.fst')

attribute [local irreducible] CommonPivot.find attempt in
theorem synth_poly : ComputableInPolyTime synth G O := by
  let p := id' (encIn := G)
  have first : ComputableInPolyTime (fun q => CommonPivot.find q.2.1) G (encOption L) :=
    CommonPivot.find_poly.comp p.snd'.fst'
  have branch : ComputableInPolyTime (fun p : Guarded.Query × Literal Nat =>
      attempt (p.1,p.2.1)) (encPair G L) O :=
    attempt_poly.comp ((fst G L).prod (snd G L).fst')
  have solve := optionElimWithInput (body := fun q l => attempt (q,l.1)) first (const none) branch
  apply (shape_poly.ite solve (const none)).of_enc_eq
  intro q
  cases h : CommonPivot.find q.2.1 <;> simp [synth,h]

end CanonicalResidual.FourCube.SharedPivot
