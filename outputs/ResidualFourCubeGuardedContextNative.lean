import ResidualFourCubeGuardedContext

namespace CanonicalResidual.FourCube.Guarded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := FourCube.encQuad
abbrev encQuery := encPair C (encPair C Q)

private theorem terms_poly : ComputableInPolyTime terms Q C := by
  let t := id' (encIn := Q)
  exact cons' t.fst' (cons' t.snd'.fst'
    (cons' t.snd'.snd'.fst' (cons' t.snd'.snd'.snd' (const []))))

private theorem flipRow_poly : ComputableInPolyTime (List.map Unate.flip) R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

theorem alphabet_poly : ComputableInPolyTime alphabet encQuery R := by
  let q := id' (encIn := encQuery)
  exact BinaryAffine.boundary_poly.comp
    (listAppend' q.fst' (listAppend' q.snd'.fst' (terms_poly.comp q.snd'.snd')))

theorem work_poly : ComputableInPolyTime work encQuery encQuery := by
  let q := id' (encIn := encQuery)
  have ready := BinaryAffine.summary_poly.comp (q.fst'.prod alphabet_poly)
  exact ready.prod (((map flipRow_poly).comp q.snd'.fst').prod q.snd'.snd')

theorem accepted_poly (cap : Nat) : ComputableInPolyTime (accepted cap) (encPair encQuery R) B := by
  let I := encPair encQuery R
  let data := fst I R
  let q := data.fst'
  let row := snd I R
  let pins := listAppend' row (flipRow_poly.comp data.snd')
  have test := (Context.escape_poly cap).comp (q.fst'.prod (pins.prod q.snd'.fst'))
  have options := terms_poly.comp (fst encQuery R).snd'.snd'
  exact bool_not.comp (anyWithInput (test := fun (p : Query × Clause Nat) t =>
    Context.escape cap (p.1.1,t ++ p.2.map Unate.flip,p.1.2.1)) options test)

theorem summary_poly (cap : Nat) : ComputableInPolyTime (summary cap) encQuery C := by
  let I := encPair encQuery encQuery
  let q := fst I R
  let domain := (ConsequenceClosure.shortWords_poly L 2).comp (alphabet_poly.comp (fst encQuery encQuery))
  have check := (accepted_poly cap).comp (q.snd'.prod (snd I R))
  exact (filterWithInput (test := fun (p : Query × Query) r => accepted cap (p.2,r))
    domain check).comp (id'.prod work_poly)

theorem witness_poly : ComputableInPolyTime witness encQuery B := by
  let q := id' (encIn := encQuery)
  let phases := terms_poly.comp q.snd'.snd'
  have hole := (Context.escape_poly 4).comp (q.fst'.prod ((const (encOut := R) []).prod phases))
  let pairs := fst encQuery R
  have fails : ComputableInPolyTime (fun p : Query × Clause Nat =>
      !BinaryAffine.blocked p.1.1 (p.2.map Unate.flip)) (encPair encQuery R) B :=
    bool_not.comp (BinaryAffine.blocked_poly.comp (pairs.fst'.prod (flipRow_poly.comp (snd encQuery R))))
  have guard := anyWithInput (test := fun (p : Query) r => !BinaryAffine.blocked p.1 (r.map Unate.flip))
    q.snd'.fst' fails
  exact bool_or' hole guard

theorem ready_poly (cap : Nat) : ComputableInPolyTime (ready cap) encQuery B := by
  let q := id' (encIn := encQuery)
  have short := (computableInPolyTime_all_length_le 2).comp q.fst'
  have count := unary_le' ((length_list R).comp q.snd'.fst') (const cap)
  exact bool_and' short count

theorem synth_poly (cap : Nat) : ComputableInPolyTime (synth cap) encQuery (encOption C) := by
  let q := id' (encIn := encQuery)
  have checked : ComputableInPolyTime finish encQuery (encOption C) :=
    witness_poly.ite (const none) ((optionSome C).comp q.fst')
  exact (ready_poly cap).ite (checked.comp ((summary_poly cap).prod q.snd')) (const none)

end CanonicalResidual.FourCube.Guarded
