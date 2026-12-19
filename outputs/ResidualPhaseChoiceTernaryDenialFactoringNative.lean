import ResidualPhaseChoiceTernaryDenialFactoring
import ResidualPhaseChoiceTernaryDenialNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Factoring

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Ternary (Entry)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev U := encUnary
private abbrev D := encPair R U
private abbrev G := encList D
private abbrev V := encPair U L
private abbrev Vs := encList V
private abbrev E := encPair V V
private abbrev T := encList E
private abbrev S := encPair G T
private abbrev J := encPair V (encPair V V)
private abbrev Js := encList J
private abbrev H := encPair E Vs
private abbrev Hs := encList H
private abbrev I := encPair H U
private abbrev Is := encList I

set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

theorem group_key_poly : ComputableInPolyTime groupKey J E := by
  let tail := snd V E
  exact (fst V E).prod tail.fst'

theorem thirds_poly : ComputableInPolyTime (fun p : List Entry × Edge => thirds p.1 p.2) (encPair Js E) Vs := by
  let k := encPair Js E
  let f := fst k J
  let entry := snd k J
  have chosen := filterWithInput (test := fun (p : List Entry × Edge) t => groupKey t == p.2)
    (fst Js E) (beq (group_key_poly.comp entry) f.snd')
  exact (AutarkyProfile.dedup_poly V).comp ((map (snd V E).snd').comp chosen)

theorem groups_poly : ComputableInPolyTime groups Js Hs := by
  let edge := snd Js E
  let keys := (AutarkyProfile.dedup_poly E).comp (map group_key_poly)
  exact mapWithInput (f := fun xs k => (k,thirds xs k)) keys (edge.prod thirds_poly)

theorem representative_poly : ComputableInPolyTime representative H J := by
  let k := fst E Vs
  let third := (headD (encA := V) (encL := Vs) (0,0,true)).comp (snd E Vs)
  exact k.fst'.prod (k.snd'.prod third)

theorem prototypes_poly : ComputableInPolyTime prototypes Js Js :=
  (map representative_poly).comp groups_poly

theorem book_poly : ComputableInPolyTime (fun p : List Domain × List Entry => book p.1 p.2)
    (encPair G Js) Is := by
  let k := encPair U Hs
  let a := fst k I
  let e := snd k I
  have offset := cutoff_poly.comp (fst G Js)
  have labels := groups_poly.comp (snd G Js)
  have shifted := mapWithInput (f := fun (p : Nat × List Group) e => (e.1,p.1 + e.2))
    ((zipIdx H).comp (snd U Hs)) (e.fst'.prod (unary_add' a.fst' e.snd'))
  apply (shifted.comp (offset.prod labels)).of_enc_eq
  intro p
  apply congrArg Is
  apply List.ext_getElem
  · simp [book]
  · intro i h h'
    simp [book,List.getElem_zipIdx,Nat.add_comm]

theorem tails_at_poly : ComputableInPolyTime (fun p : Book × Nat => tailsAt p.1 p.2) (encPair Is U) Vs := by
  let k := encPair Is U
  let a := fst k I
  let g := snd k I
  have found := findWithInput (test := fun (p : Book × Nat) g => g.2 == p.2)
    (fst Is U) (beq g.snd' a.snd')
  have choose := optionElimWithInput (body := fun (_ : Book × Nat) g => g.1.2)
    found (const []) g.fst'.snd'
  exact choose.of_enc_eq (fun p => by
    cases h : p.1.find? (fun g => g.2 == p.2) <;> simp [tailsAt,h])

theorem excludes_poly :
    ComputableInPolyTime (fun p : Book × Edge => excludes p.1 p.2.1 p.2.2) (encPair Is E) B := by
  let b := fst Is E
  let a := (snd Is E).fst'
  let c := (snd Is E).snd'
  let allowed := contains (tails_at_poly.comp (b.prod a.fst')) c
  exact bool_and' (beq a.snd' (const (encOut := L) (2,true))) allowed

theorem retains_poly : ComputableInPolyTime (fun p : Book × Edge => retains p.1 p.2)
    (encPair Is E) B := by
  let b := fst Is E
  let e := snd Is E
  let swapped := excludes_poly.comp (b.prod (e.snd'.prod e.fst'))
  exact bool_not.comp (bool_or' excludes_poly swapped)

attribute [local irreducible] compile prototypes book retains in
theorem compile_factored_poly :
    ComputableInPolyTime (fun p : State × List Entry => compileFactored p.1 p.2) (encPair S Js) S := by
  let f := fst S Js
  let xs := snd S Js
  have skeleton := compile_poly.comp (f.prod (prototypes_poly.comp xs))
  have index := book_poly.comp (f.fst'.prod xs)
  let k := encPair S Is
  let p := fst k E
  let e := snd k E
  have rel := filterWithInput (test := fun (p : State × Book) e => retains p.2 e)
    (fst S Is).snd' (retains_poly.comp (p.snd'.prod e))
  exact ((fst S Is).fst'.prod rel).comp (skeleton.prod index)

end CanonicalResidual.ProjectionWidth.ChoicePair.TernaryDenial.Factoring
