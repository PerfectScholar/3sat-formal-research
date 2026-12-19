import ResidualChoiceFrontierMajorityValueSplitMergeOrder

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encList encNat
private abbrev F := encList N
private abbrev E := encPair encNat encNat
private abbrev R := BatchBinary.encRow
private abbrev Context := encPair encCNF F
private abbrev WithRow := encPair Context N

private def apartPair (p : Nat × Nat) : CNF Nat := apart p.1 p.2

private theorem apart_poly : ComputableInPolyTime apartPair E encCNF := by
  let u := fst encNat encNat
  let v := snd encNat encNat
  let last := const (encIn := E) (encOut := R) ([] : Clause Nat)
  have plus := cons' (u.prod (const true)) (cons' (v.prod (const true)) last)
  have minus := cons' (u.prod (const false)) (cons' (v.prod (const false)) last)
  exact cons' plus (cons' minus (const ([] : CNF Nat)))

private theorem first_poly : ComputableInPolyTime (fun r : List Nat => r.headD 0) N encNat :=
  (listGetDWithInput (id' (encIn := N)) (const 0) 0).of_enc_eq (fun r => by cases r <;> rfl)

private theorem final_poly : ComputableInPolyTime (fun r : List Nat => r.getLastD 0) N encNat := by
  have native := listGetDWithInput (id' (encIn := N)) (unary_sub' (length_list encNat) (const 1)) 0
  exact native.of_enc_eq (fun r => by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getD_eq_getElem?_getD])

private theorem endpointTags_poly :
    ComputableInPolyTime (fun f : Form => f.map fun r => (r.headD 0,r.getLastD 0)) F (encList E) :=
  map (first_poly.prod final_poly)

private def colorEdges (es : Edges) : CNF Nat := es.flatMap apartPair

private theorem colorEdges_poly : ComputableInPolyTime colorEdges (encList E) encCNF :=
  flatMapWithInput (f := fun (_ : Edges) p => apartPair p) id'
    (apart_poly.comp (snd (encList E) E))

set_option maxHeartbeats 550000 in
theorem colorCNF_poly : ComputableInPolyTime colorCNF F encCNF :=
  (colorEdges_poly.comp endpointTags_poly).of_enc_eq (fun f =>
    congrArg encCNF (List.flatMap_map (fun r : List Nat => (r.headD 0,r.getLastD 0))
      apartPair f).symm)

private theorem rowOrder_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Form) × List Nat => orientRow (TwoSAT.assignment p.1.1) p.2)
      WithRow N := by
  let r := snd Context N
  have first := listGetDWithInput r (const 0) 0
  have mid := listGetDWithInput r (const 1) 0
  have last := listGetDWithInput r (const 2) 0
  have reverse := cons' last (cons' mid (cons' first (const ([] : List Nat))))
  have shape := beq ((length_list encNat).comp r) (const 3)
  have color := TwoSAT.computableInPolyTime_assignment.comp ((fst Context N).fst'.prod first)
  refine (shape.ite (color.ite r reverse) r).of_enc_eq ?_
  rintro ⟨⟨g,_⟩,_ | ⟨u,_ | ⟨m,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases h : TwoSAT.assignment g u <;> rfl
  · rfl

theorem orientUsingFormula_poly :
    ComputableInPolyTime (fun p : CNF Nat × Form => orient p.2 (TwoSAT.assignment p.1)) Context F :=
  mapWithInput (f := fun (p : CNF Nat × Form) r => orientRow (TwoSAT.assignment p.1) r)
    (snd encCNF F) rowOrder_poly

theorem chooseOrder_poly : ComputableInPolyTime chooseOrder F (encOption F) := by
  have can := TwoSAT.computableInPolyTime_solve.comp (fst encCNF F)
  have verified := beq TernarySharing.checkTernary_poly (const (some true))
  have tested : ComputableInPolyTime (fun g : Form =>
      if TernarySharing.checkTernary g == some true then some g else none) F (encOption F) :=
    verified.ite (optionSome F) (const none)
  have colored := tested.comp orientUsingFormula_poly
  have body := can.ite colored (const none)
  have package : ComputableInPolyTime (fun f : Form => (colorCNF f,f)) F Context :=
    colorCNF_poly.prod id'
  exact (body.comp package).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.Roles
