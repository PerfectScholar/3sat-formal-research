import AffineConditionalSyndromeSharedPure

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedPure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SharedChoice

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev G := encPair R R
private abbrev S := encPair encGroups R
private abbrev K := encPair S R
private abbrev Q := encList C

private theorem heads_poly : ComputableInPolyTime heads encGroups R :=
  (flatten L).comp (SharedChoice.panel_poly false)

private theorem literals_poly : ComputableInPolyTime literals encGroups R :=
  (flatten L).comp SharedChoice.independent_poly

theorem pureTest_poly : ComputableInPolyTime pureTest encGroups B := by
  let h := (fst (encPair encGroups L) L).snd'
  let l := snd (encPair encGroups L) L
  have agree := bool_or' (bool_not.comp (beq h.fst' l.fst')) (beq h.snd' l.snd')
  have scan : ComputableInPolyTime (fun p : Groups × Literal Nat =>
      (literals p.1).all fun l => (p.2.1 != l.1) || (p.2.2 == l.2)) (encPair encGroups L) B :=
    allWithInput (literals_poly.comp (fst encGroups L)) agree
  exact allWithInput heads_poly scan

private theorem pinned_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => pinned p.1 p.2) (encPair R N) B :=
  anyWithInput (fst R N) (beq (snd (encPair R N) L).fst' (fst (encPair R N) L).snd')

private theorem capture_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => capture p.1 p.2) (encPair R R) B :=
  allWithInput (snd R R) (pinned_poly.comp ((fst (encPair R R) L).fst'.prod (snd (encPair R R) L).fst'))

private theorem kept_poly : ComputableInPolyTime (fun p : Groups × Clause Nat => kept p.1 p.2) S C := by
  have keep := capture_poly.comp ((fst S G).snd'.prod (snd S G).fst')
  exact (map (snd R R)).comp (filterWithInput (fst encGroups R) keep)

private theorem deny_poly : ComputableInPolyTime deny R C :=
  map (cons' ((fst N B).prod (bool_not.comp (snd N B))) (const []))

theorem query_poly : ComputableInPolyTime (fun p : (Groups × Clause Nat) × Clause Nat => query p.1.1 p.1.2 p.2) K C := by
  let source := fst S R
  let left := source.snd'
  let right := snd S R
  have body := kept_poly.comp (source.fst'.prod (listAppend' left right))
  exact listAppend' (listAppend' body (deny_poly.comp left)) (deny_poly.comp right)

theorem queries_poly : ComputableInPolyTime queries encGroups Q := by
  have overRight : ComputableInPolyTime (fun p : Groups × Clause Nat =>
      (panel p.1 true).map (query p.1 p.2)) S Q :=
    mapWithInput (panel_poly true |>.comp (fst encGroups R)) query_poly
  exact flatMapWithInput (panel_poly false) overRight

private theorem thinTest_poly : ComputableInPolyTime thinTest encGroups B :=
  allWithInput id' (unary_le' ((length_list L).comp (snd encGroups G).snd') (const 2))

theorem decideSafety_poly : ComputableInPolyTime decideSafety encGroups (encOption B) := by
  have search := anyWithInput (test := fun (_ : Groups) f => TwoSAT.solve f) queries_poly
    (TwoSAT.computableInPolyTime_solve.comp (snd encGroups C))
  exact (bool_and' pureTest_poly thinTest_poly).ite ((optionSome B).comp (bool_not.comp search)) (const none)

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedPure
