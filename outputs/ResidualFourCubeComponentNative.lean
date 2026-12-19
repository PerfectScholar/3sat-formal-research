import ResidualFourCubeComponentSummary

namespace CanonicalResidual.FourCube.ComponentFrames

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime ProjectionWidth

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev K := encList N
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := FourCube.encQuad
private abbrev G := Guarded.encQuery
private abbrev F := Unate.encPhases
private abbrev Fs := encList F
private abbrev T := encPair K (encList C)
private abbrev Bank := encPair B (encList T)
private abbrev E := encPair R (encPair Q Bank)
private abbrev I := encPair G Fs
private abbrev O := encOption C

theorem frame_poly : ComputableInPolyTime frame G F := by
  let p := id' (encIn := G)
  exact p.fst'.prod p.snd'.fst'

theorem parts_poly : ComputableInPolyTime parts G Fs :=
  Component.discover_poly.comp frame_poly

theorem noEmpty_poly : ComputableInPolyTime noEmpty F B := by
  let has := contains (id' (encIn := C)) (const ([] : Clause Nat))
  let p := id' (encIn := F)
  exact bool_and' (bool_not.comp (has.comp p.fst')) (bool_not.comp (has.comp p.snd'))

theorem clip_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => clip p.1 p.2) (encPair K R) R := by
  let X := encPair K R
  have test : ComputableInPolyTime (fun p : (List Nat × Clause Nat) × Literal Nat => p.1.1.contains p.2.1)
      (encPair X L) B := contains (fst X L).fst' (snd X L).fst'
  exact filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd K R) test

theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem consistent_poly : ComputableInPolyTime consistent R B :=
  allWithInput (test := fun (pins : Clause Nat) (l : Literal Nat) => !pins.contains (Unate.flip l)) id'
    (bool_not.comp (contains (fst R L) (flip_poly.comp (snd R L))))

private theorem localInput_poly : ComputableInPolyTime localInput F PackedCover.encInput := by
  let p := id' (encIn := F)
  have q : ComputableInPolyTime localQuery F G := p.fst'.prod (p.snd'.prod (const ([],[],[],[])))
  exact q.prod (PackedCover.transversal_poly.comp p.snd')

theorem localRoom_poly : ComputableInPolyTime (fun p => PackedCover.room (localInput p)) F B := by
  let p := id' (encIn := F)
  have cap := PackedCover.budget_poly.comp p.snd'
  exact PinSummary.ExteriorScope.Polarity.enough_poly.comp (cap.prod (PackedCover.transversal_poly.comp p.snd'))

theorem table_poly : ComputableInPolyTime table F T := by
  let vars := CNF.computableInPolyTime_distinctVars N
  let p := id' (encIn := F)
  have names := listAppend' (vars.comp p.fst') (vars.comp p.snd')
  have bits := PackedCover.tables_poly.comp localInput_poly
  exact names.prod bits.snd'.fst'

theorem localCheck_poly : ComputableInPolyTime (fun p : Table × Clause Nat => localCheck p.1 p.2)
    (encPair T R) B := by
  let X := encPair T R
  have trimmed := clip_poly.comp ((fst T R).fst'.prod (snd T R))
  have no := bool_not.comp BinaryAffine.blocked_poly
  let Y := encPair T R
  have check : ComputableInPolyTime (fun p : (Table × Clause Nat) × CNF Nat =>
      !BinaryAffine.blocked p.2 p.1.2) (encPair Y C) B :=
    no.comp ((snd Y C).prod (fst Y C).snd')
  have all := anyWithInput (encA := C)
    (test := fun (p : Table × Clause Nat) t => !BinaryAffine.blocked t p.2) (fst T R).snd' check
  exact all.comp ((fst T R).prod trimmed)

theorem board_poly : ComputableInPolyTime board (encPair F Fs) Bank := by
  let p := id' (encIn := encPair F Fs)
  exact (noEmpty_poly.comp p.fst').ite ((const true).prod ((map table_poly).comp p.snd')) (const (false,[]))

theorem allows_poly : ComputableInPolyTime allows (encPair Bank R) B := by
  let p := id' (encIn := encPair Bank R)
  have each := localCheck_poly.comp ((snd (encPair Bank R) T).prod (fst (encPair Bank R) T).snd')
  have all := allWithInput (test := fun (p : Board × Clause Nat) t => localCheck t p.2) p.fst'.snd' each
  exact bool_and' p.fst'.fst' (bool_and' (consistent_poly.comp p.snd') all)

theorem ready_poly : ComputableInPolyTime ready I B := by
  let p := id' (encIn := I)
  have base := (computableInPolyTime_all_length_le 2).comp p.fst'.fst'
  have wide := (computableInPolyTime_all_length_le 3).comp p.fst'.snd'.fst'
  have checkedParts := allWithInput (test := fun (_ : Input) u => PackedCover.room (localInput u))
    p.snd' (localRoom_poly.comp (snd I F))
  exact bool_and' base (bool_and' wide checkedParts)

private theorem prepare_poly : ComputableInPolyTime prepare I E := by
  let p := id' (encIn := I)
  have alphabet := Guarded.alphabet_poly.comp p.fst'
  have bank := board_poly.comp ((frame_poly.comp p.fst').prod p.snd')
  exact alphabet.prod (p.fst'.snd'.snd'.prod bank)

theorem terms_poly : ComputableInPolyTime terms Q C := by
  let x := id' (encIn := Q)
  exact cons' x.fst' (cons' x.snd'.fst'
    (cons' x.snd'.snd'.fst' (cons' x.snd'.snd'.snd' (const []))))

private theorem checked_poly : ComputableInPolyTime checked (encPair E R) B := by
  let X := encPair E R
  let p := fst X R
  let denies := (map flip_poly).comp p.snd'
  let pins := listAppend' (snd X R) denies
  have e := allows_poly.comp (p.fst'.snd'.snd'.prod pins)
  have phases := terms_poly.comp (fst E R).snd'.fst'
  exact bool_not.comp (anyWithInput (test := fun (p : Prepared × Clause Nat) t =>
    allows (p.1.2.2,t ++ p.2.map Unate.flip)) phases e)

theorem summary_poly : ComputableInPolyTime summary I C := by
  have candidates := (ConsequenceClosure.shortWords_poly L 2).comp (fst R (encPair Q Bank))
  exact (filterWithInput (test := fun p r => checked (p,r)) candidates checked_poly).comp prepare_poly

theorem synth_poly : ComputableInPolyTime synth G O := by
  have finish : ComputableInPolyTime Guarded.finish G O :=
    Guarded.witness_poly.ite (const none) ((optionSome C).comp (fst C (encPair C Q)))
  have run := ready_poly.ite (finish.comp (summary_poly.prod (fst G Fs).snd')) (const none)
  exact run.comp (id'.prod parts_poly)

end CanonicalResidual.FourCube.ComponentFrames
