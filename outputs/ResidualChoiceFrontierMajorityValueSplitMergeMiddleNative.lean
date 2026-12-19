import ResidualChoiceFrontierMajorityValueSplitMergeMiddleSynthesis

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

private abbrev N := encList encNat
private abbrev F := encList N
private abbrev E := encPair encNat encNat
private abbrev G := encList E
private abbrev Q := encPair F encNat
private abbrev QR := encPair F N
private abbrev P := encPair F E
private abbrev T := encPair F (encPair encNat E)
private abbrev O := encOption encNat

private theorem anyName {X : Type} {encX : X ↪ List Bool} {source : X → Form}
    {test : X → Nat → Bool} (input : ComputableInPolyTime source encX F)
    (step : ComputableInPolyTime (fun p : X × Nat => test p.1 p.2) (encPair encX encNat) encBool) :
    ComputableInPolyTime (fun x => (names (source x)).any (test x)) encX encBool :=
  anyWithInput (test := test) (Merge.names_poly.comp input) step

private theorem allName {X : Type} {encX : X ↪ List Bool} {source : X → Form}
    {test : X → Nat → Bool} (input : ComputableInPolyTime source encX F)
    (step : ComputableInPolyTime (fun p : X × Nat => test p.1 p.2) (encPair encX encNat) encBool) :
    ComputableInPolyTime (fun x => (names (source x)).all (test x)) encX encBool :=
  allWithInput (test := test) (Merge.names_poly.comp input) step

private theorem findName {X : Type} {encX : X ↪ List Bool} {source : X → Form}
    {test : X → Nat → Bool} (input : ComputableInPolyTime source encX F)
    (step : ComputableInPolyTime (fun p : X × Nat => test p.1 p.2) (encPair encX encNat) encBool) :
    ComputableInPolyTime (fun x => (names (source x)).find? (test x)) encX O :=
  findWithInput (test := test) (Merge.names_poly.comp input) step

theorem link_poly : ComputableInPolyTime (fun p : Form × Nat × Nat × Nat => link p.1 p.2.1 p.2.2.1 p.2.2.2)
    T encBool := by
  let f := fst F (encPair encNat E)
  let tail := snd F (encPair encNat E)
  let x := tail.fst'
  let u := tail.snd'.fst'
  let v := tail.snd'.snd'
  let context := fst T N
  let r := snd T N
  have xOn := contains r (x.comp context)
  have uOn := contains r (u.comp context)
  have vOn := contains r (v.comp context)
  have occur := anyWithInput (test := fun (p : Form × Nat × Nat × Nat) row =>
      row.contains p.2.1 && row.contains p.2.2.1 && row.contains p.2.2.2) f
    (bool_and' (bool_and' xOn uOn) vOn)
  have xu := ComputableInPolyTime.bne x u
  have xv := ComputableInPolyTime.bne x v
  have uv := ComputableInPolyTime.bne u v
  exact bool_and' (bool_and' (bool_and' xu xv) uv) occur

private theorem neighbor_poly : ComputableInPolyTime
    (fun p : Form × Nat × Nat => neighbor p.1 p.2.1 p.2.2) P encBool := by
  let q := fst P encNat
  let v := snd P encNat
  exact anyName (test := fun (p : Form × Nat × Nat) v => link p.1 p.2.1 p.2.2 v) (fst F E)
    (link_poly.comp (q.fst'.prod (q.snd'.fst'.prod (q.snd'.snd'.prod v))))

theorem middleCandidate_poly : ComputableInPolyTime (fun p : Form × Nat => middleCandidate p.1 p.2)
    Q encBool := by
  let A := encPair Q encNat
  let U := encPair A encNat
  let q := fst U encNat
  let f := q.fst'.fst'.fst'
  let m := q.fst'.fst'.snd'
  let a := q.fst'.snd'
  let u := q.snd'
  let v := snd U encNat
  have hu := bool_not.comp (neighbor_poly.comp (f.prod (m.prod u)))
  have hv := bool_not.comp (neighbor_poly.comp (f.prod (m.prod v)))
  have uv := link_poly.comp (f.prod (m.prod (u.prod v)))
  have au := link_poly.comp (f.prod (m.prod (a.prod u)))
  have av := link_poly.comp (f.prod (m.prod (a.prod v)))
  have check := beq uv (ComputableInPolyTime.bne au av)
  have step : ComputableInPolyTime (fun p : ((((Form × Nat) × Nat) × Nat) × Nat) =>
      !(neighbor p.1.1.1.1 p.1.1.1.2 p.1.2) || !(neighbor p.1.1.1.1 p.1.1.1.2 p.2) ||
        (link p.1.1.1.1 p.1.1.1.2 p.1.2 p.2 ==
          (link p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 !=
            link p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2)))
      (encPair U encNat) encBool := by
    exact bool_or' (bool_or' hu hv) check
  have inner := allName (test := fun (p : ((Form × Nat) × Nat) × Nat) v =>
      !(neighbor p.1.1.1 p.1.1.2 p.2) || !(neighbor p.1.1.1 p.1.1.2 v) ||
      (link p.1.1.1 p.1.1.2 p.2 v ==
        (link p.1.1.1 p.1.1.2 p.1.2 p.2 != link p.1.1.1 p.1.1.2 p.1.2 v)))
    ((fst A encNat).fst'.fst') step
  have outer := allName (test := fun (p : (Form × Nat) × Nat) u => (names p.1.1).all fun v =>
      !(neighbor p.1.1 p.1.2 u) || !(neighbor p.1.1 p.1.2 v) ||
      (link p.1.1 p.1.2 u v == (link p.1.1 p.1.2 p.2 u != link p.1.1 p.1.2 p.2 v)))
    ((fst Q encNat).fst') inner
  exact anyName (test := fun (p : Form × Nat) a => checksSides p.1 p.2 a) (fst F encNat) outer

private theorem pairs_poly : ComputableInPolyTime pairs F G := by
  let outer := fst N encNat
  let q := fst (encPair N encNat) encNat
  let v := snd (encPair N encNat) encNat
  have inner := mapWithInput (f := fun (p : List Nat × Nat) v => (p.2,v)) outer (q.snd'.prod v)
  have expand := flatMapWithInput (f := fun (xs : List Nat) u => xs.map fun v => (u,v)) id' inner
  exact expand.comp Merge.names_poly

private theorem aliasedByPair_poly : ComputableInPolyTime
    (fun p : Form × Nat × Nat => aliasedByPair p.1 p.2.1 p.2.2) P encBool := by
  let q := fst P E
  let uv := snd P E
  have left := link_poly.comp (q.fst'.prod (q.snd'.fst'.prod uv))
  have right := link_poly.comp (q.fst'.prod (q.snd'.snd'.prod uv))
  exact anyWithInput (test := fun (p : Form × Nat × Nat) (k : Nat × Nat) =>
      link p.1 p.2.1 k.1 k.2 && link p.1 p.2.2 k.1 k.2)
    (pairs_poly.comp (fst F E)) (bool_and' left right)

theorem aliasEdges_poly : ComputableInPolyTime aliasEdges F G :=
  filterWithInput (test := fun (f : Form) (p : Nat × Nat) => aliasedByPair f p.1 p.2)
    pairs_poly aliasedByPair_poly

private theorem view_poly : ComputableInPolyTime (fun p : Form × Nat => view p.1 p.2) Q O := by
  let q := fst Q encNat
  let y := snd Q encNat
  have test := Merge.connected_poly.comp ((aliasEdges_poly.comp q.fst').prod (q.snd'.prod y))
  exact findName (test := fun (p : Form × Nat) v => connected (aliasEdges p.1) p.2 v) (fst F encNat) test

theorem representative_poly : ComputableInPolyTime
    (fun p : Form × Nat => representative p.1 p.2) Q encNat := by
  refine (optionElimWithInput (body := fun (_ : Form × Nat) v => v) view_poly
    (snd F encNat) (snd Q encNat)).of_enc_eq ?_
  intro p
  simp only [representative]
  cases view p.1 p.2 <;> rfl

private theorem classCandidate_poly : ComputableInPolyTime
    (fun p : Form × Nat => classCandidate p.1 p.2) Q encBool := by
  let q := fst Q encNat
  let v := snd Q encNat
  let fv := q.fst'.prod v
  have absent := bool_not.comp (beq (representative_poly.comp fv) q.snd')
  have enabled := middleCandidate_poly.comp fv
  exact allName (test := fun (p : Form × Nat) x => !(representative p.1 x == p.2) || middleCandidate p.1 x)
    (fst F encNat) (bool_or' absent enabled)

private theorem hasClass_poly : ComputableInPolyTime
    (fun p : (Form × List Nat) × Nat => hasClass p.1.1 p.1.2 p.2) (encPair QR encNat) encBool := by
  let X := encPair QR encNat
  let q := fst X encNat
  let v := snd X encNat
  have reps := representative_poly.comp (q.fst'.fst'.prod v)
  exact anyWithInput (test := fun (p : (Form × List Nat) × Nat) x => representative p.1.1 x == p.2)
    ((fst QR encNat).snd') (beq reps q.snd')

private theorem pick_poly : ComputableInPolyTime (fun p : Form × List Nat => pick p.1 p.2) QR O := by
  let q := fst QR encNat
  let score := snd QR encNat
  have allowed := classCandidate_poly.comp (q.fst'.prod score)
  exact findName (test := fun (p : Form × List Nat) x => classCandidate p.1 x && hasClass p.1 p.2 x) (fst F N)
    (bool_and' allowed hasClass_poly)

theorem selected_poly : ComputableInPolyTime (fun p : Form × Nat => selected p.1 p.2) Q encBool := by
  let q := fst Q N
  let row := snd Q N
  have chosen := pick_poly.comp (q.fst'.prod row)
  have wanted := (optionSome encNat).comp (representative_poly.comp q)
  exact anyWithInput (test := fun (p : Form × Nat) (r : List Nat) => pick p.1 r == some (representative p.1 p.2))
    (fst F encNat) (beq chosen wanted)

private theorem seedRow_poly : ComputableInPolyTime (fun p : Form × List Nat => seedRow p.1 p.2) QR N := by
  let f := fst F N
  let row := snd F N
  let a := listGetDWithInput row (const 0) 0
  let b := listGetDWithInput row (const 1) 0
  let c := listGetDWithInput row (const 2) 0
  have lengthOk := beq ((length_list encNat).comp row) (const 3)
  have first := selected_poly.comp (f.prod a)
  have second := selected_poly.comp (f.prod b)
  have placeA := cons' b (cons' a (cons' c (const ([] : List Nat))))
  have placeC := cons' a (cons' c (cons' b (const ([] : List Nat))))
  refine (lengthOk.ite (first.ite placeA (second.ite row placeC)) row).of_enc_eq ?_
  rintro ⟨f, _ | ⟨u, _ | ⟨m, _ | ⟨v, _ | ⟨w,rest⟩⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · cases selected f u <;> cases selected f m <;> rfl
  · rfl

theorem seed_poly : ComputableInPolyTime seed F F :=
  mapWithInput (f := seedRow) id' seedRow_poly

theorem chooseMiddleOrder_poly : ComputableInPolyTime chooseMiddleOrder F (encOption F) :=
  Roles.chooseOrder_poly.comp seed_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge.MiddleChoice
