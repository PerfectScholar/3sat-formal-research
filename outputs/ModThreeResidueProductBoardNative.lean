import ModThreeResidueProductBoard
import ResidualUniqueAutarky

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Glue (Cell encCell)

set_option maxHeartbeats 6900000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encPair N N
private abbrev E := encElem
private abbrev V := encSum N K
private abbrev T := encPair V E
private abbrev R := encPair (encList T) E
private abbrev C := encList encCell

abbrev encBoard := encPair (encList K) (encList R)

private theorem x_poly : ComputableInPolyTime Cell.x encCell N :=
  Glue.encCell_x_polyTime (id' (encIn := encCell))
private theorem y_poly : ComputableInPolyTime Cell.y encCell N :=
  Glue.encCell_y_polyTime (id' (encIn := encCell))
private theorem z_poly : ComputableInPolyTime Cell.z encCell N :=
  Glue.encCell_z_polyTime (id' (encIn := encCell))
private theorem pole_poly : ComputableInPolyTime Cell.pole encCell E :=
  Glue.encCell_pole_polyTime (id' (encIn := encCell))

theorem key_poly : ComputableInPolyTime (fun p : Key => key p.1 p.2) K K := by
  let x := fst N N
  let y := snd N N
  exact ((binary_le' x y).ite id' (y.prod x)).of_enc_eq (fun p => by
    by_cases h : p.1 ≤ p.2 <;> simp [key,h])

private theorem xy_poly : ComputableInPolyTime (fun c : Cell => key c.x c.y) encCell K :=
  key_poly.comp (x_poly.prod y_poly)

private theorem xz_poly : ComputableInPolyTime (fun c : Cell => key c.x c.z) encCell K :=
  key_poly.comp (x_poly.prod z_poly)

private theorem yz_poly : ComputableInPolyTime (fun c : Cell => key c.y c.z) encCell K :=
  key_poly.comp (y_poly.prod z_poly)

theorem ports_poly : ComputableInPolyTime ports encCell (encList K) :=
  cons' xy_poly (cons' xz_poly (cons' yz_poly (const [])))

theorem equation_poly : ComputableInPolyTime equation encCell R := by
  have linear : ComputableInPolyTime (fun p : F => 1-2*p) E E := .of_finite _
  have right : ComputableInPolyTime (fun p : F => 1-p*p) E E := .of_finite _
  let s := linear.comp pole_poly
  let t : ComputableInPolyTime (fun _ : Cell => (2 : F)) encCell E := const 2
  let x := ((sumInl N K).comp x_poly).prod s
  let y := ((sumInl N K).comp y_poly).prod s
  let z := ((sumInl N K).comp z_poly).prod s
  let xy := ((sumInr N K).comp xy_poly).prod t
  let xz := ((sumInr N K).comp xz_poly).prod t
  let yz := ((sumInr N K).comp yz_poly).prod t
  exact (cons' x (cons' y (cons' z (cons' xy (cons' xz (cons' yz (const []))))))).prod
    (right.comp pole_poly)

/-- Comparison, deduplication and equation emission operate on binary
identifiers. There is no loop indexed by the maximum numeric address. -/
theorem compile_poly : ComputableInPolyTime compile C encBoard := by
  have collect : ComputableInPolyTime (fun cs : List Cell => cs.flatMap ports) C (encList K) :=
    flatMapWithInput (f := fun (_ : List Cell) c => ports c) id' (ports_poly.comp (snd C encCell))
  exact ((CanonicalResidual.AutarkyProfile.dedup_poly K).comp collect).prod (map equation_poly)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board
