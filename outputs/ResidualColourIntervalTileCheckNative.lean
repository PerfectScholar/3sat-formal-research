import ResidualColourIntervalTile
import ResidualColourApexFoldNative

namespace CanonicalResidual.ColourApexFold.IntervalTile

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encName := encNat
abbrev encNames := encList encName
abbrev encEnds := encOption encName
abbrev encPorts := encPair encEnds encEnds
abbrev encNetwork := encPair encNames (encList (encPair encName encName))

private abbrev N := encName
private abbrev V := encNames
private abbrev O := encEnds
private abbrev P := encPorts
private abbrev H := encNetwork
private abbrev B := encBool
private abbrev M := encPair H (encPair N (encPair V P))

set_option maxHeartbeats 620000

private theorem visible_slot_poly : ComputableInPolyTime
    (fun p : (Graph × Nat) × Nat => p.1.1.1.contains (p.1.2+p.2)) (encPair (encPair H N) N) B := by
  let p := fst (encPair H N) N
  let j := snd (encPair H N) N
  exact contains p.fst'.fst' (binary_add' p.snd' j)

theorem region_poly : ComputableInPolyTime (fun p : Graph × Nat => region p.1 p.2) (encPair H N) V := by
  let positions := filterWithInput (test := fun (p : Graph × Nat) j => p.1.1.contains (p.2+j))
    (const (encOut := V) slots) visible_slot_poly
  let p := fst (encPair H N) N
  let j := snd (encPair H N) N
  exact mapWithInput (f := fun (p : Graph × Nat) j => p.2+j) positions (binary_add' p.snd' j)

theorem full_poly : ComputableInPolyTime (fun p : Graph × Nat => full p.1 p.2) (encPair H N) B :=
  allWithInput (test := fun (p : Graph × Nat) j => p.1.1.contains (p.2+j))
    (const (encOut := V) slots) visible_slot_poly

theorem boundary_poly : ComputableInPolyTime (fun p : Graph × List Nat => boundary p.1 p.2) (encPair H V) V := by
  let Q := encPair H V
  let p := fst Q N
  let y := snd Q N
  let fixed := fst (encPair Q N) N
  let x := snd (encPair Q N) N
  let touches := adjacent_poly.comp (fixed.fst'.fst'.prod (x.prod fixed.snd'))
  have reaches := anyWithInput (test := fun (p : (Graph × List Nat) × Nat) x => adjacent p.1.1 x p.2)
    p.snd' touches
  let out := bool_not.comp (contains p.snd' y)
  exact filterWithInput (test := fun (p : Graph × List Nat) y => !p.2.contains y && p.2.any (fun x => adjacent p.1 x y))
    ((AutarkyProfile.dedup_poly N).comp (fst H V).fst') (bool_and' out reaches)

private theorem opt_list_poly : ComputableInPolyTime (Option.toList (α := Nat)) O V := by
  have single := cons' (snd O N) (const (encOut := V) [])
  exact (optionElimWithInput (body := fun (_ : Option Nat) a => [a]) (id' (encIn := O))
    (const (encOut := V) []) single).of_enc_eq (fun p => by cases p <;> rfl)

theorem ends_poly : ComputableInPolyTime ends P V :=
  listAppend' (opt_list_poly.comp (fst O O)) (opt_list_poly.comp (snd O O))

theorem code_poly : ComputableInPolyTime (fun p : (Nat × Ports) × Nat => code p.1.1 p.1.2 p.2)
    (encPair (encPair N P) N) N := by
  let p := fst (encPair N P) N
  let v := snd (encPair N P) N
  let name := (optionSome N).comp v
  let test := beq p.snd'.fst' name
  let test' := beq p.snd'.snd' name
  let localIndex := binary_add' (binary_sub' v p.fst') (const (encOut := N) 1)
  exact test.ite (const (encOut := N) 0) (test'.ite (const (encOut := N) 22) localIndex)

attribute [local irreducible] LargeGirthPadding.fragment code in
theorem local_match_poly : ComputableInPolyTime
    (fun p : Graph × Nat × List Nat × Ports => localMatch p.1 p.2.1 p.2.2.1 p.2.2.2) M B := by
  let key := encPair M N
  let pack := fst key N
  let q := pack.fst'
  let a := pack.snd'
  let b := snd key N
  let core := q.snd'.fst'.prod q.snd'.snd'.snd'
  let codeA := code_poly.comp (core.prod a)
  let codeB := code_poly.comp (core.prod b)
  let fromGraph := adjacent_poly.comp (q.fst'.prod (a.prod b))
  let fromTile := adjacent_poly.comp ((const (encOut := H) LargeGirthPadding.fragment).prod (codeA.prod codeB))
  let touches := bool_or' (contains q.snd'.snd'.fst' a) (contains q.snd'.snd'.fst' b)
  let compare := touches.ite (beq fromGraph fromTile) (const (encOut := B) true)
  let nodes : ComputableInPolyTime (fun p : Graph × Nat × List Nat × Ports => ends p.2.2.2 ++ p.2.2.1) M V :=
    let r := (snd H (encPair N (encPair V P))).snd'
    listAppend' (ends_poly.comp r.snd') r.fst'
  have inner := allWithInput (test := fun (p : (Graph × Nat × List Nat × Ports) × Nat) b =>
    if p.1.2.2.1.contains p.2 || p.1.2.2.1.contains b then
      adjacent p.1.1 p.2 b == adjacent LargeGirthPadding.fragment (code p.1.2.1 p.1.2.2.2 p.2)
        (code p.1.2.1 p.1.2.2.2 b)
    else true) (nodes.comp (fst M N)) compare
  exact allWithInput nodes inner

end CanonicalResidual.ColourApexFold.IntervalTile
