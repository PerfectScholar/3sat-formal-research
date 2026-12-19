import ResidualPrivateXORProjection
import ResidualAffineUnitPropagationNative
import ResidualPairProjectionNative

namespace CanonicalResidual.PhaseJoin.PrivateXORProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encEqn encSystem encNames)
open AffineDenialFusion (Query encQuery)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
abbrev encTriple := encPair encNat (encPair encNat encNat)
abbrev encLoads := encPair encRow (encPair encRow encRow)
private abbrev encMark := encPair encNames encNat
private abbrev encMarkedRow := encPair encMark encRow
private abbrev encTripletCNF := encPair encTriple encCNF

theorem names_poly : ComputableInPolyTime names encTriple encNames := by
  let l := fst encNat (encPair encNat encNat)
  let r := snd encNat (encPair encNat encNat)
  exact cons' l (cons' r.fst' (cons' r.snd' (const ([] : List Nat))))

theorem membership_poly : ComputableInPolyTime (fun p : List Nat × Nat => p.1.contains p.2) encMark encBool := by
  let ctx := fst encMark encNat
  let item := snd encMark encNat
  have result := anyWithInput (test := fun p v => decide (p.2 = v)) (fst encNames encNat) (decide_eq' ctx.snd' item)
  exact result.of_enc_eq (fun ⟨xs,v⟩ => by
    apply congrArg encBool
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq]
    exact ⟨fun h => ⟨v,h,rfl⟩,fun ⟨w,hw,eq⟩ => eq.symm ▸ hw⟩)

private theorem matchSide_poly : ComputableInPolyTime
    (fun p : (List Nat × Nat) × (Literal Nat × Literal Nat) => matchSide p.1 p.2.1 p.2.2)
    (encPair encMark (encPair encLit encLit)) encBool := by
  let marks := fst encMark (encPair encLit encLit)
  let ls := snd encMark (encPair encLit encLit)
  have guard := decide_eq' ls.fst' (marks.snd'.prod (const false))
  have outside := bool_not.comp (membership_poly.comp (marks.fst'.prod ls.snd'.fst'))
  exact bool_and' guard outside

private theorem offered_poly : ComputableInPolyTime offered encMarkedRow encRow := by
  let mark := fst encMark encRow
  let c := snd encMark encRow
  let l := (headD (encA := encLit) (encL := encRow) (0,false)).comp c
  let r := listGetDWithInput c (const 1) (0,false)
  have left := matchSide_poly.comp (mark.prod (l.prod r))
  have right := matchSide_poly.comp (mark.prod (r.prod l))
  let nil := const (encIn := encMarkedRow) (encOut := encRow) ([] : Clause Nat)
  have two := decide_eq' ((length_list encLit).comp c) (const 2)
  have data := left.ite (cons' r nil) (right.ite (cons' l nil) nil)
  exact two.ite data nil

set_option maxHeartbeats 2000000 in
private theorem load_poly : ComputableInPolyTime load (encPair encMark encCNF) encRow := by
  let p := fst (encPair encMark encCNF) encRow
  let c := snd (encPair encMark encCNF) encRow
  have build : ComputableInPolyTime (fun q : ((List Nat × Nat) × CNF Nat) × Clause Nat => offered (q.1.1,q.2))
      (encPair (encPair encMark encCNF) encRow) encRow := offered_poly.comp (p.fst'.prod c)
  exact flatMapWithInput (encB := encLit) (f := fun (p : (List Nat × Nat) × CNF Nat) (c : Clause Nat) => offered (p.1,c))
    (snd encMark encCNF) build

private theorem loads_poly : ComputableInPolyTime loads encTripletCNF encLoads := by
  let t := fst encTriple encCNF
  let f := snd encTriple encCNF
  let h := names_poly.comp t
  exact (load_poly.comp ((h.prod t.fst').prod f)).prod
    ((load_poly.comp ((h.prod t.snd'.fst').prod f)).prod (load_poly.comp ((h.prod t.snd'.snd').prod f)))

private theorem touches_poly : ComputableInPolyTime touches (encPair encTriple encRow) encBool := by
  let p := fst (encPair encTriple encRow) encLit
  let l := snd (encPair encTriple encRow) encLit
  have here : ComputableInPolyTime (fun p : (Triple × Clause Nat) × Literal Nat => (names p.1.1).contains p.2.1)
      (encPair (encPair encTriple encRow) encLit) encBool := membership_poly.comp ((names_poly.comp p.fst').prod l.fst')
  exact anyWithInput (test := fun (p : Triple × Clause Nat) (l : Literal Nat) => (names p.1).contains l.1)
    (snd encTriple encRow) here

private theorem exterior_poly : ComputableInPolyTime exterior encTripletCNF encCNF := by
  have probe := touches_poly.comp ((fst encTripletCNF encRow).fst'.prod (snd encTripletCNF encRow))
  exact filterWithInput (test := fun (p : Triple × CNF Nat) c => !touches (p.1,c))
    (snd encTriple encCNF) (bool_not.comp probe)

private theorem legal_poly : ComputableInPolyTime legal (encPair encTriple encRow) encBool := by
  let input := encPair encTriple encRow
  let p := fst input encNat
  let v := snd input encNat
  have test := offered_poly.comp (((names_poly.comp p.fst').prod v).prod p.snd')
  have nonempty := bool_not.comp (decide_eq' ((length_list encLit).comp test) (const 0))
  let hit := anyWithInput (test := fun (p : Triple × Clause Nat) v => !(offered ((names p.1,v),p.2)).isEmpty)
    (names_poly.comp (fst encTriple encRow)) (nonempty.of_enc_eq (fun p => by
      simp only [Function.comp_apply]
      have compare (ls : Clause Nat) : (!ls.isEmpty) = (!decide (ls.length = 0)) := by
        cases ls <;> rfl
      exact congrArg encBool (compare (offered ((names p.1.1,p.2),p.1.2)))))
  exact bool_or' (bool_not.comp touches_poly) hit

private theorem headRow_poly : ComputableInPolyTime headRow encQuery encEqn :=
  (headD (encA := encEqn) (encL := encList encEqn) (⟨[],false⟩ : Eqn)).comp (fst encSystem encCNF)

theorem hidden_poly : ComputableInPolyTime hidden encQuery encTriple := by
  let vs := encAffineEquation_vars_polyTime encNat headRow_poly
  exact (listGetDWithInput vs (const 0) 0).prod
    ((listGetDWithInput vs (const 1) 0).prod (listGetDWithInput vs (const 2) 0))

private theorem frame_poly : ComputableInPolyTime frame encQuery encSystem :=
  listDropWithInput (fst encSystem encCNF) (const 1)

private theorem distinctNames_poly : ComputableInPolyTime distinctNames encTriple encBool := by
  let a := fst encNat (encPair encNat encNat)
  let b := snd encNat (encPair encNat encNat)
  have ne := fun {γ} {enc : γ ↪ List Bool} (x y : γ → Nat) (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat) => bool_not.comp (decide_eq' hx hy)
  exact (bool_and' (ne _ _ a b.fst') (bool_and' (ne _ _ a b.snd') (ne _ _ b.fst' b.snd'))).of_enc_eq (fun _ => by simp [distinctNames])

private theorem separate_poly : ComputableInPolyTime separate (encPair encTriple encSystem) encBool := by
  let inEnc := encPair encTriple encSystem
  let p := fst inEnc encEqn
  let e := snd inEnc encEqn
  let pp := fst (encPair inEnc encEqn) encNat
  let v := snd (encPair inEnc encEqn) encNat
  let test := bool_not.comp (membership_poly.comp ((names_poly.comp pp.fst'.fst').prod v))
  have row := allWithInput (test := fun (p : (Triple × AffineRows.Equations) × Eqn) v => !(names p.1.1).contains v)
    (encAffineEquation_vars_polyTime encNat e) test
  exact allWithInput (test := fun (p : Triple × AffineRows.Equations) e => e.vars.all fun v => !(names p.1).contains v)
    (snd encTriple encSystem) row

theorem check_poly : ComputableInPolyTime check encQuery encBool := by
  have width := decide_eq' ((length_list encNat).comp (encAffineEquation_vars_polyTime encNat headRow_poly)) (const 3)
  have odd := encAffineEquation_rhs_polyTime encNat headRow_poly
  let p := fst encQuery encRow
  have okay := legal_poly.comp ((hidden_poly.comp p).prod (snd encQuery encRow))
  have each := allWithInput (test := fun q c => legal (hidden q,c)) (snd encSystem encCNF) okay
  exact bool_and' (bool_and' (bool_and' (bool_and' odd width) (distinctNames_poly.comp hidden_poly))
    (separate_poly.comp (hidden_poly.prod frame_poly))) each

private theorem expand_poly : ComputableInPolyTime expand encLoads encCNF := by
  let l := fst encRow (encPair encRow encRow)
  let r := snd encRow (encPair encRow encRow)
  have unary : ComputableInPolyTime unitCNF encRow encCNF := map (cons' id' (const ([] : Clause Nat)))
  have first := CrossingProjection.resolve_poly.comp ((unary.comp l).prod (unary.comp r.fst'))
  exact CrossingProjection.resolve_poly.comp (first.prod (unary.comp r.snd'))

theorem output_poly : ComputableInPolyTime output encQuery encQuery := by
  let pair := hidden_poly.prod (snd encSystem encCNF)
  exact frame_poly.prod (listAppend' (exterior_poly.comp pair) (expand_poly.comp (loads_poly.comp pair)))

abbrev encFactored := encPair encSystem (encPair encCNF encLoads)

theorem factored_poly : ComputableInPolyTime factored encQuery encFactored := by
  let pair := hidden_poly.prod (snd encSystem encCNF)
  exact frame_poly.prod ((exterior_poly.comp pair).prod (loads_poly.comp pair))

private theorem count_poly : ComputableInPolyTime outputCount encQuery encUnary := by
  let pair := hidden_poly.prod (snd encSystem encCNF)
  let ls := loads_poly.comp pair
  let len := length_list encLit
  have product := unary_mul' (unary_mul' (len.comp ls.fst') (len.comp ls.snd'.fst')) (len.comp ls.snd'.snd')
  exact unary_add' ((length_list encRow).comp (exterior_poly.comp pair)) product

theorem tryBounded_poly : ComputableInPolyTime tryBounded encQuery (encOption encQuery) := by
  have size := unary_le' count_poly ((length_list encRow).comp (snd encSystem encCNF))
  exact (bool_and' check_poly size).ite ((optionSome encQuery).comp output_poly) (const none)

end CanonicalResidual.PhaseJoin.PrivateXORProjection

#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.tryBounded_poly
#print axioms CanonicalResidual.PhaseJoin.PrivateXORProjection.factored_poly
