import ResidualChoiceFrontierMajorityWide

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev L := encList W
private abbrev N := encList encNat
private abbrev T := encPair N L
private abbrev F := encList T
private abbrev Q := encPair L encUnary

private theorem hasPrefix_poly :
    ComputableInPolyTime (fun p : List Word × Word => hasPrefix p.1 p.2) (encPair L W) encBool := by
  let goal := (fst (encPair L W) W).snd'
  let row := snd (encPair L W) W
  have word := listTakeWithInput row ((length_list V).comp goal)
  exact anyWithInput (test := fun (p : List Word × Word) r => r.take p.2.length == p.2)
    (fst L W) (beq word goal)

theorem parents_poly :
    ComputableInPolyTime (fun p : List Word × Nat => parents p.1 p.2) Q L := by
  let P := encPair Q W
  let i := snd P encUnary
  let context := fst P encUnary
  have spans := range.comp (fst Q W).snd'
  have rows := mapWithInput (f := fun (p : (List Word × Nat) × Word) i => p.2.take i)
    spans (listTakeWithInput context.snd' i)
  have all := flatMapWithInput (f := fun (p : List Word × Nat) r =>
    (List.range p.2).map fun i => r.take i) (fst L encUnary) rows
  exact (AutarkyProfile.dedup_poly W).comp all

private theorem children_poly : ComputableInPolyTime children W L :=
  mapWithInput (f := fun (w : Word) x => w ++ [x]) (const palette)
    (listAppend' (fst W V) (cons' (snd W V) (const ([] : Word))))

theorem missing_poly :
    ComputableInPolyTime (fun p : List Word × Nat => missing p.1 p.2) Q L := by
  have generated := flatMapWithInput (f := fun (_ : List Word × Nat) w => children w)
    parents_poly (children_poly.comp (snd Q W))
  have all := cons' (const ([] : Word)) generated
  have keep := bool_not.comp (hasPrefix_poly.comp ((fst Q W).fst'.prod (snd Q W)))
  exact filterWithInput (test := fun (p : List Word × Nat) w => !hasPrefix p.1 w) all keep

private theorem pin_poly : ComputableInPolyTime pin (encPair encNat V) T := by
  let a := cons' (fst encNat V) (const ([] : List Nat))
  let b := cons' (snd encNat V) (const ([] : Word))
  exact a.prod (cons' b (const ([] : List Word)))

theorem pins_poly : ComputableInPolyTime (fun p : List Nat × Word => pins p.1 p.2) (encPair N W) F :=
  (map pin_poly).comp (zip encNat V)

theorem satisfiableBySweep_poly : ComputableInPolyTime satisfiableBySweep F encBool :=
  BlockSummary.check_poly.comp (sweep_poly.prod (const (([],[]) : List Nat × Word)))

theorem noExtra_poly : ComputableInPolyTime noExtra T encBool := by
  let H := encPair N F
  let P := encPair H L
  let head := fst P W
  let word := snd P W
  have prepared := pins_poly.comp (head.fst'.fst'.prod word)
  have combined := listAppend' prepared head.fst'.snd'
  have ask := bool_not.comp (satisfiableBySweep_poly.comp combined)
  have all := allWithInput (test := fun (p : (List Nat × Network) × List Word) w =>
    !satisfiableBySweep (pins p.1.1 w ++ p.1.2)) (snd H L) ask
  have header := fst N L
  have width := (length_list encNat).comp header
  have missing := missing_poly.comp (RowProjection.rows_poly.prod width)
  exact all.comp ((header.prod pairs_poly).prod missing)

theorem pairNetwork_poly : ComputableInPolyTime pairNetwork F F :=
  flatMapWithInput (f := fun (_ : Network) t => pairs t) id' (pairs_poly.comp (snd F T))

theorem recognizes_poly : ComputableInPolyTime recognizes F encBool := by
  have cover := allWithInput (test := fun (_ : Network) t => noExtra t) id' (noExtra_poly.comp (snd F T))
  exact bool_and' (Ordered.recognizes_poly.comp pairNetwork_poly) cover

theorem decideWide_poly : ComputableInPolyTime decideWide F (encOption encBool) :=
  recognizes_poly.ite ((optionSome encBool).comp satisfiableBySweep_poly) (const none)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide
