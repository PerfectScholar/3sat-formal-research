import ResidualConditionalHornFactoredBlockers
import ResidualConditionalHornFeedbackNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encPair C R

theorem external_poly : ComputableInPolyTime external N N :=
  binary_mul' (const 2) id'

private theorem ext_lit_poly : ComputableInPolyTime extLit L L :=
  (external_poly.comp (fst N B)).prod (snd N B)

private theorem ext_row_poly : ComputableInPolyTime (Clause.relabel external) R R := map ext_lit_poly

private theorem path_poly : ComputableInPolyTime path R R :=
  listAppend' (filter (snd N B)) ((listReverse L).comp (filter (bool_not.comp (snd N B))))

private theorem keys_poly : ComputableInPolyTime keys R C := by
  let n := unary_sub' (length_list L) (const 2)
  let input := encPair R U
  let tail := listDropWithInput (fst R U) (unary_add' (snd R U) (const 1))
  exact mapWithInput (f := fun r i => r.drop (i+1)) (unary_range' n) tail

private theorem wide_poly : ComputableInPolyTime (fun r : Row => decide (3 < r.length)) R B :=
  unary_lt' (const 3) (length_list L)

attribute [local irreducible] keys path in
private theorem wide_keys_poly : ComputableInPolyTime wideKeys R C :=
  (wide_poly.ite (keys_poly.comp path_poly) (const [])).of_enc_eq (fun r => by simp [wideKeys])

attribute [local irreducible] wideKeys in
theorem table_poly : ComputableInPolyTime table C C :=
  (AutarkyProfile.dedup_poly R).comp
    (flatMapWithInput (f := fun (_ : Rows) r => wideKeys r) id' (wide_keys_poly.comp (snd C R)))

private theorem index_agrees (t : List Row) (q : Row) :
    @List.idxOf Row instBEqOfDecidableEq q t = t.idxOf q := by
  induction t with
  | nil => rfl
  | cons head tail ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

private theorem gate_poly :
    ComputableInPolyTime (fun p : List Row × Row => gate p.1 p.2) T N := by
  have index : ComputableInPolyTime (fun p : List Row × Row => p.1.idxOf p.2) T N :=
    (unary_to_binary.comp (idxOf R)).of_enc_eq (fun _ => by simp only [Function.comp_apply,index_agrees])
  exact binary_add' (binary_mul' (const 2) index) (const 1)

attribute [local irreducible] gate extLit Clause.relabel in
private theorem rule_poly :
    ComputableInPolyTime (fun p : List Row × Row => rule p.1 p.2) T R := by
  let row := snd C R
  let prev := gate_poly.comp ((fst C R).prod (listDropWithInput row (const 1)))
  let first := ext_lit_poly.comp (listHeadDWithInput row (const (encOut := L) (0,false)))
  let put := cons' (gate_poly.prod (const (encOut := B) true)) (const [])
  let small := listAppend' (ext_row_poly.comp row) put
  let big := cons' first (cons' (prev.prod (const (encOut := B) false)) put)
  exact ((unary_le' ((length_list L).comp row) (const 2)).ite small big).of_enc_eq (fun p => by
    simp only [rule,Function.comp_apply,decide_eq_true_eq,List.drop_one])

attribute [local irreducible] gate extLit path Clause.relabel in
private theorem top_poly :
    ComputableInPolyTime (fun p : List Row × Row => top p.1 p.2) T R := by
  let row := snd C R
  let reordered := path_poly.comp row
  let first := ext_lit_poly.comp (listHeadDWithInput reordered (const (encOut := L) (0,false)))
  let prev := gate_poly.comp ((fst C R).prod (listDropWithInput reordered (const 1)))
  let big := cons' first (cons' (prev.prod (const (encOut := B) false)) (const []))
  exact ((wide_poly.comp row).ite big (ext_row_poly.comp row)).of_enc_eq (fun p => by
    simp only [top,Function.comp_apply,decide_eq_true_eq,List.drop_one])

attribute [local irreducible] table rule top in
theorem pack_poly : ComputableInPolyTime pack C C := by
  let input := encPair C C
  let each := (fst input R).fst'.prod (snd input R)
  have clauses : ComputableInPolyTime (fun p : Rows × Rows =>
      (p.1.map (rule p.1)) ++ p.2.map (top p.1)) input C :=
    listAppend' (mapWithInput (f := fun (p : Rows × Rows) r => rule p.1 r)
      (fst C C) (rule_poly.comp each))
      (mapWithInput (f := fun (p : Rows × Rows) r => top p.1 r)
        (snd C C) (top_poly.comp each))
  exact clauses.comp (table_poly.prod id')

#print axioms table_poly
#print axioms pack_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored
