import ResidualChoiceFrontierMajorityValueSplitMergeGuard

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encList encNat
private abbrev F := encList N
private abbrev E := encPair encNat encNat
private abbrev G := encList E
private abbrev Q := encPair F N
private abbrev Endpoints := encPair encNat encNat
private abbrev PairQuery := encPair F Endpoints
private abbrev GraphQuery := encPair G Endpoints
private abbrev Opt := encOption encBool
private abbrev Net := encList (encPair N (encList (encList Opt)))

theorem merge_poly : ComputableInPolyTime merge F Net :=
  flatMapWithInput (f := fun (_ : Form) r => ladder r) id' (ladder_poly.comp (snd F N))

private theorem head_poly : ComputableInPolyTime (List.head? (α := Nat)) N (encOption encNat) := by
  exact (findWithInput (test := fun (_ : List Nat) (_ : Nat) => true)
    (id' (encIn := N)) (const true)).of_enc_eq (fun xs => by cases xs <;> rfl)

private theorem last_poly : ComputableInPolyTime (List.getLast? (α := Nat)) N (encOption encNat) := by
  have index := unary_sub' (length_list encNat) (const 1)
  have last := listGetDWithInput (id' (encIn := N)) index 0
  have empty := beq (id' (encIn := N)) (const ([] : List Nat))
  refine (empty.ite (const none) ((optionSome encNat).comp last)).of_enc_eq ?_
  intro ns
  cases ns with
  | nil => rfl
  | cons u rest =>
    have bound : (u::rest).length-1 < (u::rest).length := by simp
    change (encOption encNat) ((u::rest).getLast?) = (encOption encNat)
      (some ((u::rest).getD ((u::rest).length-1) 0))
    rw [List.getLast?_eq_getElem?,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
    rfl

private theorem optList_poly : ComputableInPolyTime (Option.toList (α := Nat)) (encOption encNat) N := by
  have chosen := cons' (snd (encOption encNat) encNat) (const ([] : List Nat))
  exact (optionElimWithInput (body := fun (_ : Option Nat) v => [v]) id' (const []) chosen).of_enc_eq
    (fun x => by cases x <;> rfl)

theorem starts_poly : ComputableInPolyTime starts F N := by
  have out := flatMapWithInput (f := fun (_ : Form) r => r.head?.toList) id'
    (optList_poly.comp (head_poly.comp (snd F N)))
  exact out.of_enc_eq (fun _ => by simp [starts,List.filterMap_eq_flatMap_toList])

theorem ends_poly : ComputableInPolyTime ends F N := by
  have out := flatMapWithInput (f := fun (_ : Form) r => r.getLast?.toList) id'
    (optList_poly.comp (last_poly.comp (snd F N)))
  exact out.of_enc_eq (fun _ => by simp [ends,List.filterMap_eq_flatMap_toList])

theorem edges_poly : ComputableInPolyTime edges F G := by
  have next := (listDropWithInput (id' (encIn := N)) (const 1)).of_enc_eq
    (show ∀ r : List Nat,N r.tail = N (r.drop 1) by intro r; cases r <;> rfl)
  have row := (zip encNat encNat).comp (id'.prod next)
  exact flatMapWithInput (f := fun (_ : Form) r => r.zip r.tail) id' (row.comp (snd F N))

private theorem falseEdges_poly {X : Type} {encX : X ↪ List Bool} {b : X → Nat → Bool}
    (test : ComputableInPolyTime (fun p : X × Nat => b p.1 p.2) (encPair encX encNat) encBool) :
    ComputableInPolyTime (fun p : Edges × X => falseEdges p.1 (b p.2)) (encPair G encX) G := by
  let input := encPair G encX
  let source := (fst input E).snd'
  let arc := snd input E
  have atLeft := test.comp (source.prod arc.fst')
  have atRight := test.comp (source.prod arc.snd')
  exact filterWithInput (test := fun (p : Edges × X) (e : Nat × Nat) => !b p.2 e.1 && !b p.2 e.2)
    (fst G encX) (bool_and' (bool_not.comp atLeft) (bool_not.comp atRight))

private theorem contains_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => p.1.contains p.2) (encPair N encNat) encBool :=
  contains (fst N encNat) (snd N encNat)

private theorem keepFalse_poly :
    ComputableInPolyTime (fun p : List Nat × List Nat => keepFalse p.1 p.2) (encPair N N) N :=
  filterWithInput (test := fun (p : List Nat × List Nat) v => !p.2.contains v) (fst N N)
    (bool_not.comp (contains_poly.comp ((fst (encPair N N) encNat).snd'.prod
      (snd (encPair N N) encNat))))

private theorem edgePair_poly : ComputableInPolyTime edgePair E encCNF := by
  let u := fst encNat encNat
  let v := snd encNat encNat
  let terminal := const (encIn := E) (encOut := BatchBinary.encRow) ([] : Clause Nat)
  have up := cons' (u.prod (const false)) (cons' (v.prod (const true)) terminal)
  have down := cons' (v.prod (const false)) (cons' (u.prod (const true)) terminal)
  exact cons' up (cons' down (const ([] : CNF Nat)))

private theorem edgeCNF_poly : ComputableInPolyTime edgeCNF G encCNF :=
  flatMapWithInput (f := fun (_ : Edges) e => edgePair e) id' (edgePair_poly.comp (snd G E))

private theorem units_poly (b : Bool) :
    ComputableInPolyTime (fun ns => ns.map (unit b)) N encCNF :=
  map (cons' (id'.prod (const b)) (const ([] : Clause Nat)))

theorem pinned_poly :
    ComputableInPolyTime (fun q : Edges × List Nat × List Nat => pinned q.1 q.2.1 q.2.2)
      (encPair G (encPair N N)) encCNF := by
  let pins := snd G (encPair N N)
  exact listAppend' (listAppend' ((units_poly true).comp pins.fst') ((units_poly false).comp pins.snd'))
    (edgeCNF_poly.comp (fst G (encPair N N)))

theorem connected_poly :
    ComputableInPolyTime (fun q : Edges × Nat × Nat => connected q.1 q.2.1 q.2.2) GraphQuery encBool := by
  let ends := snd G E
  have one := cons' ends.fst' (const ([] : List Nat))
  have two := cons' ends.snd' (const ([] : List Nat))
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp
    (pinned_poly.comp ((fst G E).prod (one.prod two))))

theorem fixedFormula_poly :
    ComputableInPolyTime (fun q : Form × List Nat => fixedFormula q.1 q.2) Q encCNF := by
  let f := fst F N
  let on := snd F N
  have keep := (falseEdges_poly contains_poly).comp ((edges_poly.comp f).prod on)
  have l := keepFalse_poly.comp ((starts_poly.comp f).prod on)
  have r := keepFalse_poly.comp ((ends_poly.comp f).prod on)
  exact pinned_poly.comp (keep.prod (l.prod r))

theorem liftTest_poly : ComputableInPolyTime (fun q : Form × List Nat => liftTest q.1 q.2) Q encBool :=
  bool_and' (bool_not.comp (contains (fst F N) (const ([] : List Nat))))
    (TwoSAT.computableInPolyTime_solve.comp fixedFormula_poly)

private theorem without_poly :
    ComputableInPolyTime (fun p : Edges × Nat => without p.1 p.2) (encPair G encNat) G :=
  falseEdges_poly (b := fun w v => v == w) (beq (snd encNat encNat) (fst encNat encNat))

theorem induced_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => induced p.1 p.2) (encPair G N) G :=
  falseEdges_poly (encX := N) (b := fun (vs : List Nat) v => !vs.contains v) (bool_not.comp contains_poly)

theorem names_poly : ComputableInPolyTime (fun f : Form => f.flatten.dedup) F N := by
  have flat := flatMapWithInput (f := fun (_ : Form) ns => ns) id' (snd F N)
  exact ((AutarkyProfile.dedup_poly encNat).comp flat).of_enc_eq (fun _ => by simp)

theorem mandatory_poly :
    ComputableInPolyTime (fun q : Form × Nat × Nat => mandatory q.1 q.2.1 q.2.2)
      PairQuery N := by
  let q := fst PairQuery encNat
  let v := snd PairQuery encNat
  have prepared := without_poly.comp ((edges_poly.comp q.fst').prod v)
  have disconnected := bool_not.comp (connected_poly.comp (prepared.prod q.snd'))
  have eqStart := beq v q.snd'.fst'
  have eqEnd := beq v q.snd'.snd'
  exact filterWithInput (test := fun (p : Form × Nat × Nat) w =>
    w == p.2.1 || w == p.2.2 || !connected (without (edges p.1) w) p.2.1 p.2.2)
    (names_poly.comp (fst F E)) (bool_or' (bool_or' eqStart eqEnd) disconnected)

theorem mandatoryClause_poly :
    ComputableInPolyTime (fun q : Form × List Nat => mandatoryClause q.1 q.2) Q encBool := by
  let p := fst (encPair Q N) encNat
  let v := snd (encPair Q N) encNat
  have fits := contains_poly.comp (p.fst'.snd'.prod v)
  have all := allWithInput (test := fun (q : (Form × List Nat) × List Nat) v => q.1.2.contains v)
    (snd Q N) fits
  exact anyWithInput (test := fun (q : Form × List Nat) r => r.all q.2.contains) (fst F N) all

theorem pairTest_poly :
    ComputableInPolyTime (fun q : Form × Nat × Nat => pairTest q.1 q.2.1 q.2.2)
      PairQuery Opt := by
  let source := fst F E
  let uv := snd F E
  let graph := edges_poly.comp source
  have first := connected_poly.comp (graph.prod uv)
  have row := mandatoryClause_poly.comp (source.prod mandatory_poly)
  have remaining := induced_poly.comp (graph.prod mandatory_poly)
  have changed := connected_poly.comp (remaining.prod uv)
  exact (bool_not.comp first).ite (const (some true))
    (row.ite (const (some true)) (changed.ite (const (some false)) (const none)))

theorem pairTests_poly : ComputableInPolyTime pairTests F (encList Opt) := by
  let p := fst (encPair F encNat) encNat
  let v := snd (encPair F encNat) encNat
  have test := pairTest_poly.comp (p.fst'.prod (p.snd'.prod v))
  have left := (AutarkyProfile.dedup_poly encNat).comp starts_poly
  have right := (AutarkyProfile.dedup_poly encNat).comp ends_poly
  have endpoints := mapWithInput (f := fun (p : Form × Nat) v => pairTest p.1 p.2 v)
    (right.comp (fst F encNat)) test
  exact flatMapWithInput (f := fun (f : Form) u => (ends f).dedup.map (pairTest f u)) left endpoints

theorem checkSharing_poly : ComputableInPolyTime checkSharing F Opt := by
  let B := encList Opt
  have hasEmpty := contains (id' (encIn := F)) (const ([] : List Nat))
  have hasNo := contains (id' (encIn := B)) (const (some false))
  have allYes := allWithInput (test := fun (_ : List (Option Bool)) p => p == some true)
    (id' (encIn := B)) (beq (snd B Opt) (const (some true)))
  have result := hasNo.ite (const (encOut := Opt) (some false)) (allYes.ite (const (some true)) (const none))
  exact hasEmpty.ite (const (some true)) (result.comp pairTests_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge
