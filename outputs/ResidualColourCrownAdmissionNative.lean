import ResidualColourCrownAdmissionExact
import ResidualColourCrownRecoveryNative

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open Turing.MultiTapeTM ComputableInPolyTime
open TerminalPadding.PairBank.Choice

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
abbrev encGraph := encPair V Es
private abbrev L := encPair V V
private abbrev B := encBool
private abbrev G := encGraph
private abbrev K := encPair G (encPair L Es)
private abbrev T := encPair N V
private abbrev Bs := encList T
private abbrev Q := encPair K (encPair G Bs)

set_option maxHeartbeats 1000000

theorem plan_poly : ComputableInPolyTime Plan.make G K := by
  let assembled := (id' (encIn := G)).prod CrownRecovery.layout_poly
  exact ((fst G L).prod ((snd G L).prod CrownRecovery.representatives_poly)).comp assembled

private theorem tag_poly : ComputableInPolyTime (fun q : Plan × Nat => q.1.tag q.2) (encPair K N) N :=
  SignedTwin.lookup_poly.comp ((fst K N).snd'.snd'.prod (snd K N))

private theorem induced_poly : ComputableInPolyTime (fun p : Plan => induce p.graph p.core) K G :=
  induce_poly.comp ((fst G (encPair L Es)).prod (snd G (encPair L Es)).fst'.fst')

theorem output_poly : ComputableInPolyTime Plan.output K G := by
  let dedup := ((AutarkyProfile.dedup_poly N).comp (fst V Es)).prod
    ((AutarkyProfile.dedup_poly E).comp (snd V Es))
  exact dedup.comp (SignedTwin.emit_poly.comp (induced_poly.prod (snd G (encPair L Es)).snd'))

private theorem tags_ok_poly : ComputableInPolyTime Plan.tagsOK K B := by
  let F := encPair K N
  let input := fst K N
  let image := tag_poly
  let ends := contains input.snd'.fst'.fst' image
  let stable := beq (tag_poly.comp (input.prod image)) image
  exact allWithInput (test := fun (p : Plan) x => p.core.contains (p.tag x) && (p.tag (p.tag x) == p.tag x))
    (snd G (encPair L Es)).fst'.fst' (bool_and' ends stable)

private theorem edge_ok_poly : ComputableInPolyTime (fun z : Plan × Edge => z.1.edgeOK z.2) (encPair K E) B := by
  let p := fst K E
  let e := snd K E
  let core := p.snd'.fst'.fst'
  let stems := p.snd'.fst'.snd'
  let atLeft := contains stems e.fst'
  let atRight := contains stems e.snd'
  let same := bne (tag_poly.comp (p.prod e.fst')) (tag_poly.comp (p.prod e.snd'))
  let inner := bool_and' (bool_and' (contains core e.fst') (contains core e.snd')) same
  exact bool_or' (bool_or' inner (bool_and' atLeft (bool_not.comp atRight)))
    (bool_and' atRight (bool_not.comp atLeft))

private theorem attachments_poly :
    ComputableInPolyTime (fun z : Plan × Nat => z.1.attachments z.2) (encPair K N) V := by
  let F := encPair K N
  let q := fst F N
  let near := adjacent_poly.comp (q.fst'.fst'.prod (q.snd'.prod (snd F N)))
  let chosen := filterWithInput (test := fun (p : Plan × Nat) w => adjacent p.1.graph p.2 w)
    (fst K N).snd'.fst'.fst' near
  exact mapWithInput (f := fun (p : Plan × Nat) w => p.1.tag w) chosen
    (tag_poly.comp (q.fst'.prod (snd F N)))

private theorem same_attachment_poly : ComputableInPolyTime Plan.sameAttachment V B := by
  let p := fst V N
  let v := snd V N
  let head := listHead?WithInput p
  have first : ComputableInPolyTime (fun p : List Nat × Nat => p.1.headD p.2) (encPair V N) N :=
    (optionGetDWithInput head v).of_enc_eq (fun p => by cases p.1 <;> rfl)
  exact allWithInput (test := fun (xs : List Nat) x => x == xs.headD x) (id' (encIn := V)) (beq v first)

private theorem quartet_poly : ComputableInPolyTime (fun p : Plan × Nat => p.1.quartet p.2) (encPair K N) V := by
  let F := encPair K N
  let q := fst F N
  let names := filterWithInput (test := fun (p : Plan × Nat) v => p.1.tag v == p.2)
    (fst K N).snd'.fst'.fst' (beq (tag_poly.comp (q.fst'.prod (snd F N))) q.snd')
  exact listTakeWithInput names (const 4)

private theorem book_poly : ComputableInPolyTime (fun p : Plan × List Nat => p.1.book p.2) (encPair K V) Bs := by
  let F := encPair K V
  let row := (snd F N).prod (quartet_poly.comp ((fst F N).fst'.prod (snd F N)))
  exact mapWithInput (f := fun (p : Plan × List Nat) r => (r,p.1.quartet r)) (snd K V) row

theorem prepared_poly : ComputableInPolyTime Plan.prepare K Q := by
  have candidates := book_poly.comp ((id' (encIn := K)).prod output_poly.fst')
  exact (id' (encIn := K)).prod (output_poly.prod candidates)

private theorem pick_poly : ComputableInPolyTime (fun p : Book × Nat => pick p.1 p.2) (encPair Bs N) V := by
  let F := encPair Bs N
  let name := snd Bs N
  let hit := findWithInput (test := fun (p : Book × Nat) r => r.1 == p.2) (fst Bs N)
    (beq (snd F T).fst' (fst F T).snd')
  exact (optionGetDWithInput hit (name.prod (const ([] : List Nat)))).snd'

private abbrev Crossing := Graph × (List Nat × List Nat)
private abbrev F := encPair G (encPair V V)
private abbrev X := encPair (encPair G E) V

private theorem misses_poly :
    ComputableInPolyTime (fun p : (Graph × Edge) × List Nat => misses p.1.1 p.1.2.1 p.1.2.2 p.2) X V := by
  let q := (fst X N).fst'
  let r := snd X N
  let a := adjacent_poly.comp (q.fst'.prod (q.snd'.fst'.prod r))
  let b := adjacent_poly.comp (q.fst'.prod (q.snd'.snd'.prod r))
  exact filterWithInput (test := fun (p : (Graph × Edge) × List Nat) x =>
    !adjacent p.1.1 p.1.2.1 x && !adjacent p.1.1 p.1.2.2 x)
    (snd (encPair G E) V) (bool_and' (bool_not.comp a) (bool_not.comp b))

theorem crossing_poly :
    ComputableInPolyTime (fun p : Crossing => crossingOK p.1 p.2.1 p.2.2) F B := by
  let A := encPair F N
  let q := fst A N
  let graph := q.fst'.fst'
  let right := q.fst'.snd'.snd'
  let a := q.snd'
  let b := snd A N
  let missing := misses_poly.comp ((graph.prod (a.prod b)).prod right)
  let count := length_list_binary' missing
  let good := bool_or' (beq a b) (binary_le' count (const (encOut := N) 1))
  let inner := allWithInput (test := fun (p : Crossing × Nat) b =>
    (p.2 == b) || decide ((misses p.1.1 p.2 b p.1.2.2).length ≤ 1)) (fst F N).snd'.fst' good
  exact allWithInput (test := fun (p : Crossing) a =>
    p.2.1.all (fun b => (a == b) || decide ((misses p.1 a b p.2.2).length ≤ 1)))
    (snd G (encPair V V)).fst' inner

private theorem tagged_crossing_poly :
    ComputableInPolyTime (fun p : Prepared × Edge => taggedCrossing p.1 p.2) (encPair Q E) B := by
  let q := fst Q E
  let e := snd Q E
  let cache := q.snd'.snd'
  let a := pick_poly.comp (cache.prod e.fst')
  let b := pick_poly.comp (cache.prod e.snd')
  exact crossing_poly.comp (q.fst'.fst'.prod (a.prod b))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem check_poly : ComputableInPolyTime check Q B := by
  let data := fst K (encPair G Bs)
  let edgeScan := allWithInput (test := fun (p : Plan) e => p.edgeOK e)
    (fst G (encPair L Es)).snd' edge_ok_poly
  let stemScan := allWithInput (test := fun (p : Plan) s => p.stemOK s)
    (snd G (encPair L Es)).fst'.snd' (same_attachment_poly.comp attachments_poly)
  let b := snd K (encPair G Bs)
  let cache := b.snd'
  let size := length_list_binary' (snd Q T).snd'
  let four := allWithInput (test := fun (_ : Prepared) row => decide (row.2.length = 4))
    cache (decide_eq' size (const 4))
  let crosses := allWithInput (test := taggedCrossing) b.fst'.snd' tagged_crossing_poly
  exact bool_and' (bool_and' (bool_and' (bool_and' (tags_ok_poly.comp data) (edgeScan.comp data))
    (stemScan.comp data)) four) crosses

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem try_shrink_poly : ComputableInPolyTime tryShrink G (encOption G) := by
  have normalized : ComputableInPolyTime CutFactor.prepare G G :=
    induce_poly.comp ((id' (encIn := G)).prod ((AutarkyProfile.dedup_poly N).comp (fst V Es)))
  let checkThis := prepared_poly.comp (plan_poly.comp normalized)
  let view := snd K (encPair G Bs)
  let output := view.fst'
  let original := (fst K (encPair G Bs)).fst'
  let smaller := unary_lt' ((length_list N).comp output.fst') ((length_list N).comp original.fst')
  let result := (bool_and' check_poly smaller).ite ((optionSome G).comp output) (const (encOut := encOption G) none)
  exact result.comp checkThis

theorem shrink_poly : ComputableInPolyTime shrink G G :=
  optionGetDWithInput try_shrink_poly (id' (encIn := G))

end CanonicalResidual.ColourApexFold.CrownAdmission
