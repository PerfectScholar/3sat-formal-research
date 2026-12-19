import ResidualFourCubeSummary
import ResidualScopeGuardPrivateNative

namespace CanonicalResidual.FourCube

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
abbrev encQuad := encPair R (encPair R (encPair R R))
private abbrev T := encPair R (encPair R R)
private abbrev Ns := encList N
private abbrev M := encPair B (encPair B (encPair B B))
private abbrev S := encList M
private abbrev Ss := encList S

private theorem join_poly : ComputableInPolyTime (fun p : Mask × Mask => join p.1 p.2) (encPair M M) M := by
  let x := fst M M
  let y := snd M M
  exact (bool_or' x.fst' y.fst').prod ((bool_or' x.snd'.fst' y.snd'.fst').prod
    ((bool_or' x.snd'.snd'.fst' y.snd'.snd'.fst').prod (bool_or' x.snd'.snd'.snd' y.snd'.snd'.snd')))

private theorem advance_poly : ComputableInPolyTime (fun p : List Mask × List Mask => advance p.1 p.2)
    (encPair S S) S := by
  let I := encPair S S
  let J := encPair I M
  let K := encPair J M
  let first := (fst K M).snd'
  let last := snd K M
  let target := (fst K M).fst'.snd'
  have possible := anyWithInput (test := fun (p : ((List Mask × List Mask) × Mask) × Mask) s =>
      join p.2 s == p.1.2) (fst J M).fst'.snd' (beq (join_poly.comp (first.prod last)) target)
  have got := anyWithInput (test := fun (p : (List Mask × List Mask) × Mask) s =>
      p.1.2.any fun m => join s m == p.2) (fst I M).fst' possible
  exact filterWithInput (test := fun (p : List Mask × List Mask) dst =>
    p.1.any fun src => p.2.any fun m => join src m == dst) (const (encOut := S) allMasks) got

theorem run_poly : ComputableInPolyTime run Ss S := by
  apply foldl_of_bounded_growth id' (const (encOut := S) [zero]) advance_poly (growth := (S allMasks).length)
  intro states column
  have kept : (advance states column).Sublist allMasks := List.filter_sublist
  exact (length_encList_sublist M kept).trans (Nat.le_add_left _ _)

private theorem rejects_poly : ComputableInPolyTime (fun p : (Term × Nat) × Bool => rejects p.1.1 p.1.2 p.2)
    (encPair (encPair R N) B) B := by
  let c := fst (encPair R N) B
  exact PureSweep.contains_poly.comp (c.fst'.prod (c.snd'.prod (bool_not.comp (snd (encPair R N) B))))

private abbrev U := encPair (encPair T N) B
private abbrev V := encPair (encPair encQuad N) B

private theorem allowed_poly : ComputableInPolyTime (fun p : (Triple × Nat) × Bool => allowed p.1.1 p.1.2 p.2) U B := by
  let point := fst (encPair T N) B
  let t := point.fst'
  let v := point.snd'
  have cell (p : Bool) : ComputableInPolyTime (fun x : (Triple × Nat) × Bool => !rejects x.1.1.1 x.1.2 p) U B :=
    bool_not.comp (rejects_poly.comp ((t.fst'.prod v).prod (const p)))
  have cell₂ (p : Bool) : ComputableInPolyTime (fun x : (Triple × Nat) × Bool => !rejects x.1.1.2.1 x.1.2 p) U B :=
    bool_not.comp (rejects_poly.comp ((t.snd'.fst'.prod v).prod (const p)))
  have cell₃ (p : Bool) : ComputableInPolyTime (fun x : (Triple × Nat) × Bool => !rejects x.1.1.2.2 x.1.2 p) U B :=
    bool_not.comp (rejects_poly.comp ((t.snd'.snd'.prod v).prod (const p)))
  let caseBit (a b c : Bool) := bool_and' (bool_and' (bool_and' (cell a) (cell₂ b)) (cell₃ c))
    (beq (const (BoundaryStates.majority a b c)) (snd (encPair T N) B))
  let pairs (a b : Bool) := bool_or' (caseBit a b false) (caseBit a b true)
  let side (a : Bool) := bool_or' (pairs a false) (pairs a true)
  apply (bool_or' (side false) (side true)).of_enc_eq
  intro p
  simp [allowed]

theorem mask_poly : ComputableInPolyTime (fun p : (Quad × Nat) × Bool => mask p.1.1 p.1.2 p.2) V M := by
  let point := fst (encPair encQuad N) B
  let q := point.fst'
  let v := point.snd'
  let b := snd (encPair encQuad N) B
  exact (rejects_poly.comp ((q.fst'.prod v).prod b)).prod
    ((rejects_poly.comp ((q.snd'.fst'.prod v).prod b)).prod
      ((rejects_poly.comp ((q.snd'.snd'.fst'.prod v).prod b)).prod
        (rejects_poly.comp ((q.snd'.snd'.snd'.prod v).prod b))))

private abbrev P := encPair encQuad T
private abbrev D := encPair P N

private theorem column_poly : ComputableInPolyTime (fun p : (Quad × Triple) × Nat => column p.1.1 p.1.2 p.2) D S := by
  let data := fst D B
  let b := snd D B
  let v := data.snd'
  have legal := allowed_poly.comp ((data.fst'.snd'.prod v).prod b)
  have options := filterWithInput (test := fun (p : (Quad × Triple) × Nat) b => allowed p.1.2 p.2 b)
    (const (encOut := encList B) [false,true]) legal
  exact mapWithInput (f := fun (p : (Quad × Triple) × Nat) b => mask p.1.1 p.2 b) options
    (mask_poly.comp ((data.fst'.fst'.prod v).prod b))

theorem terms_poly : ComputableInPolyTime terms encQuad C := by
  have q := id' (encIn := encQuad)
  exact cons' q.fst' (cons' q.snd'.fst' (cons' q.snd'.snd'.fst' (cons' q.snd'.snd'.snd' (const []))))

theorem names_poly : ComputableInPolyTime names encQuad Ns :=
  (CNF.computableInPolyTime_distinctVars N).comp terms_poly

theorem hole_poly : ComputableInPolyTime (fun p : Quad × Triple => hole p.1 p.2) P B := by
  have cols := mapWithInput (f := fun (p : Quad × Triple) v => column p.1 p.2 v)
    (names_poly.comp (fst encQuad T)) column_poly
  exact contains (run_poly.comp cols) (const full)

theorem closedCheck_poly : ComputableInPolyTime closedCheck encQuad B := by
  let X := encPair encQuad R
  let Y := encPair X R
  let p := fst Y R
  let q := p.fst'.fst'
  let t := p.fst'.snd'.prod (p.snd'.prod (snd Y R))
  have last := allWithInput (test := fun (p : (Quad × Term) × Term) z => !hole p.1.1 (p.1.2,p.2,z))
    (terms_poly.comp (fst X R).fst') (bool_not.comp (hole_poly.comp (q.prod t)))
  have middle := allWithInput (test := fun (p : Quad × Term) y => (terms p.1).all fun z => !hole p.1 (p.2,y,z))
    (terms_poly.comp (fst encQuad R)) last
  exact allWithInput (test := fun q x => (terms q).all fun y => (terms q).all fun z => !hole q (x,y,z)) terms_poly middle

private theorem flip_poly : ComputableInPolyTime flip L L := (fst N B).prod (bool_not.comp (snd N B))

theorem conflict_poly : ComputableInPolyTime conflict R B :=
  anyWithInput (test := fun t l => t.contains (flip l)) id'
    (PureSweep.contains_poly.comp ((fst R L).prod (flip_poly.comp (snd R L))))

theorem entails_poly : ComputableInPolyTime (fun p : Term × Clause Nat => entails p.1 p.2) (encPair R R) B :=
  conflict_poly.comp (listAppend' (fst R R) ((map flip_poly).comp (snd R R)))

theorem summary_poly : ComputableInPolyTime summary encQuad C := by
  let Q := encPair encQuad R
  have good := allWithInput (test := fun (p : Quad × Clause Nat) t => entails t p.2)
    (terms_poly.comp (fst encQuad R)) (entails_poly.comp ((snd Q R).prod (fst Q R).snd'))
  exact filterWithInput (test := fun q r => (terms q).all fun t => entails t r)
    (PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp names_poly) good

theorem synth_poly : ComputableInPolyTime synth encQuad (encOption C) :=
  closedCheck_poly.ite ((optionSome C).comp summary_poly) (const none)

end CanonicalResidual.FourCube
