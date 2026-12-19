import ResidualFourCubePackedCoverSummary

namespace CanonicalResidual.FourCube.PackedCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev G := Guarded.encQuery
private abbrev Q := FourCube.encQuad
abbrev encInput := encPair G K
private abbrev E := encPair R (encPair (encList C) Q)
private abbrev O := encOption C

theorem budget_poly : ComputableInPolyTime budget C U := by
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length + 2) C U :=
    unary_add' (length_list R) (const 2)
  exact (unary_mul' (unary_mul' size size) size).of_enc_eq (fun f => by simp [budget,pow_succ])

private theorem remaining_poly : ComputableInPolyTime remaining encInput K := by
  let I := encInput
  let p := id' (encIn := I)
  have cal := (CNF.computableInPolyTime_distinctVars N).comp p.fst'.snd'.fst'
  have no := bool_not.comp (contains (fst I N).snd' (snd I N))
  exact filterWithInput (test := fun (p : Input) v => !p.2.contains v) cal no

private theorem units_poly : ComputableInPolyTime units (encPair K K) C := by
  let P := encPair K K
  let v := snd P N
  let sign := contains (fst P N).snd' v
  have row : ComputableInPolyTime (fun p : (List Nat × List Nat) × Nat => [(p.2,p.1.2.contains p.2)])
      (encPair P N) R :=
    cons' (v.prod sign) (const [])
  exact mapWithInput (f := fun (p : List Nat × List Nat) v => [(v,p.2.contains v)]) (fst K K) row

theorem phase_poly : ComputableInPolyTime phase (encPair encInput K) C := by
  let p := fst encInput K
  let w := snd encInput K
  have hits := units_poly.comp (p.snd'.prod w)
  have data := (p.fst'.snd'.fst'.prod (remaining_poly.comp p)).prod w
  have frame := PinSummary.ExteriorScope.Polarity.fiber_poly.comp data
  exact listAppend' p.fst'.fst' (listAppend' hits frame)

private theorem words_poly : ComputableInPolyTime words encInput KS := by
  let p := id' (encIn := encInput)
  exact PinSummary.ExteriorScope.interior_poly.comp ((budget_poly.comp p.fst'.snd'.fst').prod p.snd')

theorem tables_poly : ComputableInPolyTime tables encInput E := by
  let I := encInput
  let p := id' (encIn := I)
  have alpha := Guarded.alphabet_poly.comp p.fst'
  let work := encPair I R
  let cell := fst work K
  have frame := phase_poly.comp (cell.fst'.prod (snd work K))
  have args := (BinaryAffine.summary_poly.comp (frame.prod cell.snd'))
  have all := (mapWithInput (f := fun (x : Input × Clause Nat) w => BinaryAffine.summary (phase (x.1,w)) x.2)
    (words_poly.comp (fst I R)) args).comp (p.prod alpha)
  exact alpha.prod (all.prod p.fst'.snd'.snd')

private theorem checked_poly : ComputableInPolyTime checked (encPair E R) B := by
  let I := encPair E R
  let p := fst I C
  let frame := snd I C
  let data := frame.prod ((const (encOut := C) []).prod p.fst'.snd'.snd')
  have test := (Guarded.accepted_poly 0).comp (data.prod p.snd')
  exact allWithInput (test := fun (x : Frames × Clause Nat) t => Guarded.accepted 0 ((t,[],x.1.2.2),x.2))
    (fst E R).snd'.fst' test

theorem summary_poly : ComputableInPolyTime summary encInput C := by
  have candidates := (ConsequenceClosure.shortWords_poly L 2).comp (fst R (encPair (encList C) Q))
  exact (filterWithInput (test := fun p r => checked (p,r)) candidates checked_poly).comp tables_poly

private theorem shape_poly : ComputableInPolyTime shape encInput B := by
  let p := id' (encIn := encInput)
  have thin := (computableInPolyTime_all_length_le 2).comp p.fst'.fst'
  have wide := PinSummary.ExteriorScope.Polarity.binaryInside_poly.comp (p.fst'.snd'.fst'.prod remaining_poly)
  exact bool_and' thin wide

private theorem room_poly : ComputableInPolyTime room encInput B := by
  let p := id' (encIn := encInput)
  have cap := budget_poly.comp p.fst'.snd'.fst'
  exact PinSummary.ExteriorScope.Polarity.enough_poly.comp (cap.prod p.snd')

theorem attempt_poly : ComputableInPolyTime attempt encInput O := by
  have finish : ComputableInPolyTime Guarded.finish G O :=
    Guarded.witness_poly.ite (const none) ((optionSome C).comp (fst C (encPair C Q)))
  exact (bool_and' shape_poly room_poly).ite (finish.comp (summary_poly.prod (fst G K).snd')) (const none)

theorem synth_poly : ComputableInPolyTime synth G O := by
  let q := id' (encIn := G)
  exact attempt_poly.comp (q.prod (transversal_poly.comp q.snd'.fst'))

end CanonicalResidual.FourCube.PackedCover
