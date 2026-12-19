import ResidualCompanionCollapse
import ResidualFourLiteralCollapseNative

namespace CanonicalResidual.CompanionCollapse

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourLiteralReturn (Mark rowMarks)

set_option maxHeartbeats 960000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev M := encPair R L
private abbrev MS := encList M
private abbrev Fe := encPair MS R

private theorem without_poly : ComputableInPolyTime (fun p : Clause Nat × Literal Nat =>
    BoundedInputResolution.without p.2 p.1) (encPair R L) R :=
  filterWithInput (fst R L) (bool_not.comp (beq (snd (encPair R L) L) (fst (encPair R L) L).snd'))

private theorem partner_poly : ComputableInPolyTime (fun p : (List Mark × Clause Nat) × Literal Nat =>
    partner p.1.1 p.1.2 p.2) (encPair Fe L) B := by
  let t := fst Fe L
  let l := snd Fe L
  let erased := without_poly.comp (t.snd'.prod l)
  let flipped := l.fst'.prod (bool_not.comp l.snd')
  exact contains t.fst' (erased.prod flipped)

private theorem shorten_poly : ComputableInPolyTime (fun p : List Mark × Clause Nat => shorten p.1 p.2) Fe R := by
  let paired := findWithInput (test := fun (p : List Mark × Clause Nat) l => partner p.1 p.2 l)
    (snd MS R) partner_poly
  let drop := without_poly.comp ((fst Fe L).snd'.prod (snd Fe L))
  let code := optionElimWithInput (body := fun (p : List Mark × Clause Nat) l => BoundedInputResolution.without l p.2)
    paired (snd MS R) drop
  exact code.of_enc_eq (fun p => by cases hit : p.2.find? (partner p.1 p.2) <;> simp [shorten,hit])

private theorem marks_poly : ComputableInPolyTime marks C MS :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => rowMarks r) id' (FourLiteralCollapse.rowMarks_poly.comp (snd C R))

theorem collapse_poly : ComputableInPolyTime collapse C C := by
  let input := (marks_poly.prod id').comp FourLiteralCollapse.normal_poly
  let args := (fst (encPair MS C) R).fst'.prod (snd (encPair MS C) R)
  let changeRows := mapWithInput (f := fun (p : List Mark × CNF Nat) r => shorten p.1 r)
    (snd MS C) (shorten_poly.comp args)
  exact (AutarkyProfile.dedup_poly R).comp (changeRows.comp input)

end CanonicalResidual.CompanionCollapse
