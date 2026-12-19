import ResidualNAEGridExecutable
import ResidualBinaryPairScanNative

/-! Native printing of a supplied square boundary with fresh binary names. -/
namespace CanonicalResidual.NAEGrid.Executable

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLabel := encPair encBool encBool
abbrev encSettings := encPair encNat encUnary
abbrev encInput := encPair BatchBinary.encRow encSettings
private abbrev encSelection := encPair encSettings encLabel
private abbrev encGuard := encPair (encPair (encPair encInput encBool) encUnary) encUnary

private theorem code_poly : ComputableInPolyTime labelCode encLabel encNat :=
  binary_add' ((fst encBool encBool).ite (const 2) (const 0))
    ((snd encBool encBool).ite (const 1) (const 0))

private theorem marker_poly {X : Type} {enc : X ↪ List Bool} {base i : X → Nat} {l : X → Label}
    (hb : ComputableInPolyTime base enc encNat) (hl : ComputableInPolyTime l enc encLabel)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => markerName (base x) (l x) (i x)) enc encNat :=
  binary_add' hb (binary_add' (binary_mul' (const 4) hi) (code_poly.comp hl))

private theorem stage_poly {X : Type} {enc : X ↪ List Bool} {base d i : X → Nat} {l : X → Label}
    (hb : ComputableInPolyTime base enc encNat) (hd : ComputableInPolyTime d enc encNat)
    (hl : ComputableInPolyTime l enc encLabel) (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => stageName (base x) (d x) (l x) (i x)) enc encNat :=
  binary_add' hb (binary_add' (binary_mul' (const 4) hd) (binary_add' (binary_mul' (const 4) hi) (code_poly.comp hl)))

private theorem linkRow_poly : ComputableInPolyTime (fun p : ((Nat × Nat) × Label) × Nat =>
    linkRow p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair encSelection encUnary) BatchBinary.encRow := by
  let sel := fst encSelection encUnary
  let base := sel.fst'.fst'
  let d := unary_to_binary.comp sel.fst'.snd'
  let l := sel.snd'
  let i := unary_to_binary.comp (snd encSelection encUnary)
  exact cons' ((stage_poly base d l i).prod (const false))
    (cons' ((marker_poly base l i).prod (const true))
      (cons' ((stage_poly base d l (binary_add' i (const 1))).prod (const true)) (const [])))

private theorem selectors_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Label => selectors p.1.1 p.1.2 p.2)
    encSelection encCNF := by
  let parts := fst encSettings encLabel
  let label := snd encSettings encLabel
  let d := unary_to_binary.comp parts.snd'
  have head := cons' ((stage_poly parts.fst' d label (const 0)).prod (const true (encOut := encBool))) (const [])
  have last := cons' ((stage_poly parts.fst' d label d).prod (const false (encOut := encBool))) (const [])
  exact cons' head (cons' last (mapWithInput (unary_range' parts.snd') linkRow_poly))

private theorem guardRow_poly : ComputableInPolyTime (fun p : ((Input × Bool) × Nat) × Nat =>
    guardRow p.1.1.1 p.1.1.2 p.1.2 p.2) encGuard BatchBinary.encRow := by
  let ij := fst (encPair (encPair encInput encBool) encUnary) encUnary
  let given := ij.fst'.fst'
  let bit := ij.fst'.snd'
  let base := given.snd'.fst'
  let d := given.snd'.snd'
  let i := ij.snd'
  let j := snd (encPair (encPair encInput encBool) encUnary) encUnary
  let a := marker_poly base (bit.prod (const false)) (unary_to_binary.comp i)
  let b := marker_poly base (bit.prod (const true)) (unary_to_binary.comp j)
  have cell := listGetDWithInput given.fst' (unary_add' (unary_mul' i d) j) (0,true)
  have lit := cell.fst'.prod (bit.ite cell.snd' (bool_not.comp cell.snd'))
  exact cons' (a.prod (const false)) (cons' (b.prod (const false)) (cons' lit (const [])))

private theorem guards_poly : ComputableInPolyTime (fun p : Input × Bool => guards p.1 p.2)
    (encPair encInput encBool) encCNF := by
  let data := fst encInput encBool
  have indices := unary_range' data.snd'.snd'
  exact flatMapWithInput indices (mapWithInput (indices.comp (fst (encPair encInput encBool) encUnary)) guardRow_poly)

theorem formula_poly : ComputableInPolyTime formula encInput encCNF := by
  let data := snd BatchBinary.encRow encSettings
  have stage (b axis : Bool) := selectors_poly.comp (data.prod (const (b,axis)))
  have cells (b : Bool) := guards_poly.comp (id'.prod (const b))
  exact flatMapConst [false,true] (fun b _ => listAppend' (stage b false) (listAppend' (stage b true) (cells b)))

end CanonicalResidual.NAEGrid.Executable

#print axioms CanonicalResidual.NAEGrid.Executable.formula_poly
