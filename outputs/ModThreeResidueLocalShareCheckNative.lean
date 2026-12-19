import ModThreeResidueLocalShareRewrite

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2850000
set_option maxRecDepth 20500
attribute [local irreducible] ComputableInPolyTime

abbrev encSite := encPair encNat encNat
abbrev encProposal := encPair encSite encSite

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encElem
private abbrev CE := encCell
private abbrev CS := encList CE
private abbrev S := encSite
private abbrev P := encProposal
private abbrev T := encPair B (encPair B B)
private abbrev L := encPair N B
private abbrev LS := encList L
private abbrev W := encPair CE T
private abbrev One := encPair CE N
private abbrev Two := encPair One One
private abbrev Test := (Cell × Nat) × (Cell × Nat)

private theorem pole_poly : ComputableInPolyTime Cell.pole CE E := by fun_prop

private theorem name_poly (k : Fin 3) : ComputableInPolyTime (fun p => boundaryName p k) E N :=
  .of_finite _

theorem read_cell_poly :
    ComputableInPolyTime (fun a : List Cell × Nat => readCell a.1 a.2) (encPair CS N) CE :=
  listGetD_binary (⟨0,0,0,0⟩ : Cell) (fst CS N) (snd CS N)

private theorem pins_poly : ComputableInPolyTime (fun a : Cell × Boundary => pins a.1 a.2) W LS := by
  let src := fst CE T
  let setting := snd CE T
  have x : ComputableInPolyTime Cell.x CE N := by fun_prop
  have y : ComputableInPolyTime Cell.y CE N := by fun_prop
  have z : ComputableInPolyTime Cell.z CE N := by fun_prop
  exact cons' ((x.comp src).prod setting.fst')
    (cons' ((y.comp src).prod setting.snd'.fst')
    (cons' ((z.comp src).prod setting.snd'.snd') (const [])))

private theorem pin_test_poly :
    ComputableInPolyTime (fun a : (Nat × Bool) × (Nat × Bool) => a.1.1 != a.2.1 || a.1.2 == a.2.2)
      (encPair L L) B := by
  let l := fst L L
  let r := snd L L
  exact bool_or' (bne l.fst' r.fst') (beq l.snd' r.snd')

private theorem left_compatible_poly :
    ComputableInPolyTime (fun a : (Nat × Bool) × List (Nat × Bool) =>
      a.2.all fun r => a.1.1 != r.1 || a.1.2 == r.2) (encPair L LS) B := by
  let I := encPair L LS
  exact allWithInput (encIn := I) (encA := L)
    (test := fun (a : (Nat × Bool) × List (Nat × Bool)) (r : Nat × Bool) =>
    a.1.1 != r.1 || a.1.2 == r.2) (snd L LS)
      (pin_test_poly.comp ((fst I L).fst'.prod (snd I L)))

private theorem list_compatible_poly :
    ComputableInPolyTime (fun a : List (Nat × Bool) × List (Nat × Bool) =>
      a.1.all fun l => a.2.all fun r => l.1 != r.1 || l.2 == r.2) (encPair LS LS) B := by
  let I := encPair LS LS
  exact allWithInput (encIn := I) (encA := L)
    (test := fun (a : List (Nat × Bool) × List (Nat × Bool)) (l : Nat × Bool) =>
    a.2.all fun r => l.1 != r.1 || l.2 == r.2) (fst LS LS)
      (left_compatible_poly.comp ((snd I L).prod (fst I L).snd'))

private theorem compatible_poly :
    ComputableInPolyTime (fun a : (Cell × Boundary) × (Cell × Boundary) =>
      compatible a.1.1 a.2.1 a.1.2 a.2.2) (encPair W W) B :=
  list_compatible_poly.comp ((pins_poly.comp (fst W W)).prod (pins_poly.comp (snd W W)))

private theorem permits_poly :
    ComputableInPolyTime (fun a : Cell × Boundary => permits a.1 a.2) W B := by
  have test : ComputableInPolyTime (fun a : F × Boundary =>
      Decidable.decide (Allowed a.1 a.2.1 a.2.2.1 a.2.2.2)) (encPair E T) B := .of_finite _
  exact test.comp ((pole_poly.comp (fst CE T)).prod (snd CE T))

private theorem observed_poly :
    ComputableInPolyTime (fun a : (F × Boundary) × Nat => observed a.1.1 a.1.2 a.2)
      (encPair (encPair E T) N) B := by
  let I := encPair E T
  have word : ComputableInPolyTime (fun a : F × Boundary => witnessWord a.1 a.2) I (encList B) :=
    .of_finite _
  exact (listGetD_binary false (word.comp (fst I N)) (snd I N)).of_enc_eq
    (fun a => congrArg B (observed_table a.1.1 a.1.2 a.2).symm)

private theorem agree_at_poly :
    ComputableInPolyTime (fun a : (Test × Boundary) × Boundary =>
      agreeAt a.1.1.1.1 a.1.1.2.1 a.1.1.1.2 a.1.1.2.2 a.1.2 a.2)
      (encPair (encPair Two T) T) B := by
  let start := fst (encPair Two T) T
  let e := snd (encPair Two T) T
  let base := start.fst'
  let b := start.snd'
  let left := base.fst'
  let right := base.snd'
  let c := left.fst'.prod b
  let d := right.fst'.prod e
  let both := bool_and' (permits_poly.comp c) (permits_poly.comp d)
  let joint := bool_and' both (compatible_poly.comp (c.prod d))
  let x := observed_poly.comp (((pole_poly.comp left.fst').prod b).prod left.snd')
  let y := observed_poly.comp (((pole_poly.comp right.fst').prod e).prod right.snd')
  exact bool_or' (bool_not.comp joint) (beq x y)

theorem compare_poly :
    ComputableInPolyTime (fun a : Test => compare a.1.1 a.2.1 a.1.2 a.2.2) Two B := by
  have inner : ComputableInPolyTime (fun a : Test × Boundary =>
      cube.all fun e => agreeAt a.1.1.1 a.1.2.1 a.1.1.2 a.1.2.2 a.2 e)
      (encPair Two T) B :=
    allWithInput (encA := T) (const cube) agree_at_poly
  exact allWithInput (encA := T) (const cube) inner

private theorem private_poly :
    ComputableInPolyTime (fun a : F × Nat => privateName a.1 a.2) (encPair E N) B := by
  have names : ComputableInPolyTime (fun p : F => (positivePacket p).vars) E (encList N) :=
    .of_finite _
  let p := fst E N
  let i := snd E N
  let live := contains (names.comp p) i
  let off (j : Fin 3) := bne i ((name_poly j).comp p)
  exact bool_and' (bool_and' (bool_and' live (off 0)) (off 1)) (off 2)

attribute [local irreducible] readCell privateName

private theorem decode_site_poly :
    ComputableInPolyTime (fun a : List Cell × Site => (readCell a.1 a.2.1,a.2.2))
      (encPair CS S) One := by
  let cs := fst CS S
  let q := snd CS S
  exact (read_cell_poly.comp (cs.prod q.fst')).prod q.snd'

private theorem local_private_poly :
    ComputableInPolyTime (fun a : Cell × Nat => privateName a.1.pole a.2) One B :=
  private_poly.comp ((pole_poly.comp (fst CE N)).prod (snd CE N))

private theorem live_site_poly :
    ComputableInPolyTime (fun a : List Cell × Site => liveSite a.1 a.2) (encPair CS S) B := by
  let cs := fst CS S
  let site := snd CS S
  let k := site.fst'
  have len : ComputableInPolyTime (fun a : List Cell × Site => a.1.length) (encPair CS S) N :=
    unary_to_binary.comp ((length_list CE).comp cs)
  have valid : ComputableInPolyTime
      (fun a : List Cell × Site => Decidable.decide (a.2.1 < a.1.length)) (encPair CS S) B :=
    binary_lt' k len
  exact bool_and' valid (local_private_poly.comp decode_site_poly)

attribute [local irreducible] liveSite compare

theorem certified_poly :
    ComputableInPolyTime (fun a : List Cell × Proposal => certified a.1 a.2) (encPair CS P) B := by
  let cs := fst CS P
  let p := snd CS P
  let x := p.fst'
  let y := p.snd'
  have first : ComputableInPolyTime (fun a : List Cell × Proposal => liveSite a.1 a.2.1) (encPair CS P) B :=
    live_site_poly.comp (cs.prod x)
  have second : ComputableInPolyTime (fun a : List Cell × Proposal => liveSite a.1 a.2.2) (encPair CS P) B :=
    live_site_poly.comp (cs.prod y)
  let namedX := decode_site_poly.comp (cs.prod x)
  let namedY := decode_site_poly.comp (cs.prod y)
  exact bool_and' (bool_and' first second) (compare_poly.comp (namedX.prod namedY))

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share
