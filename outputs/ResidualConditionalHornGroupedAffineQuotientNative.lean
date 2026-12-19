import ResidualConditionalHornGroupedAffineQuotient

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ClauseHull.Formula (unitPins)
open SemanticSupport
open ParityReach (Edge encEdge encEdges)
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4750000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev E := XORSAT.encoding
private abbrev G := encPair R C
private abbrev Gs := encList G
private abbrev M := encPair E C
private abbrev Q := encPair E (encPair C Gs)
private abbrev A := encPair B encEdges
private abbrev Y := encPair B (encList B)

private theorem take_two_poly : ComputableInPolyTime (fun r : Row => r.take 2) R R :=
  listTakeWithInput id' (const (encOut := U) 2)

private theorem item_two_poly : ComputableInPolyTime (fun r => item r 2) R L :=
  listGetDWithInput id' (const (encOut := U) 2) (0,false)

private theorem layouts_poly : ComputableInPolyTime layouts C C :=
  flatMapWithInput (f := fun (_ : Rows) r => arrangements r) id' (arrangements_poly.comp (snd C R))

private theorem heads_poly : ComputableInPolyTime heads C C :=
  (AutarkyProfile.dedup_poly R).comp (map take_two_poly)

private theorem pins_poly : ComputableInPolyTime (fun p : Rows × Row => pins p.1 p.2) (encPair C R) R := by
  let data := fst (encPair C R) R
  let row := snd (encPair C R) R
  let matching := beq (take_two_poly.comp row) data.snd'
  let groupRows := filterWithInput (test := fun (p : Rows × Row) r => r.take 2 == p.2)
    (fst C R) matching
  let flipLiteral : ComputableInPolyTime flip L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  let tails := (AutarkyProfile.dedup_poly L).comp ((map item_two_poly).comp groupRows)
  exact (AutarkyProfile.dedup_poly L).comp
    (listAppend' ((map flipLiteral).comp (snd C R)) tails)

private theorem full_poly : ComputableInPolyTime (fun p : Rows × Rows × Row => full p.1 p.2.1 p.2.2)
    (encPair C (encPair C R)) C := by
  have units : ComputableInPolyTime unitPins R C := map (cons' (id' (encIn := L)) (const []))
  have body := listAppend' (units.comp (snd C R)) FloodClosure.restrictList_poly
  exact body.comp ((fst C (encPair C R)).prod (pins_poly.comp (snd C (encPair C R))))

attribute [local irreducible] full heads layouts binary in
theorem setup_poly : ComputableInPolyTime setup C Q := by
  let input := encPair C C
  let lr := snd C C
  let keys := heads_poly.comp lr
  let seed := binary_poly.comp (fst C C)
  let ctx := fst input R
  let head := snd input R
  let payload := ctx.fst'.prod (ctx.snd'.prod head)
  have groups : ComputableInPolyTime
      (fun p : Rows × Rows => (heads p.2).map (fun h => (h,full p.1 p.2 h))) input Gs :=
    mapWithInput (f := fun (p : Rows × Rows) h => (h,full p.1 p.2 h)) keys
      (head.prod (full_poly.comp payload))
  exact ((AffineCertificate.extract_poly.comp (fst C C)).prod (seed.prod groups)).comp
    (id'.prod layouts_poly)

attribute [local irreducible] ComponentCutAffineQuotient.candidates ComponentCutAffineQuotient.equation
  AffineSharedElimination.run in
theorem evidence_poly : ComputableInPolyTime (fun p : Mixed => evidence p.1 p.2) M A := by
  let jobs := ComponentCutAffineQuotient.candidates_poly.comp (snd E C)
  let request := AffineSharedElimination.run_poly.comp
    ((fst E C).prod ((map ComponentCutAffineQuotient.equation_poly).comp jobs))
  let live := (snd encEdges Y).fst'
  let answers := (snd encEdges Y).snd'
  have choose : ComputableInPolyTime ComponentCutAffineQuotient.selected
      (encPair encEdges (encList B)) encEdges :=
    (map (fst encEdge B)).comp ((filter (snd encEdge B)).comp (zip encEdge B))
  exact (live.prod (choose.comp ((fst encEdges Y).prod answers))).comp (jobs.prod request)

theorem rewrite_poly : ComputableInPolyTime (fun p : Rows × List Edge => rewrite p.1 p.2)
    (encPair C encEdges) C := by
  have pins : ComputableInPolyTime ComponentCutAffineQuotient.pins encEdges R :=
    (map (snd N L)).comp (filter ComponentCutAffineQuotient.diagonal_poly)
  have links : ComputableInPolyTime ComponentCutAffineQuotient.links encEdges encEdges :=
    filter (bool_not.comp ComponentCutAffineQuotient.diagonal_poly)
  let src := fst C encEdges
  let tags := snd C encEdges
  exact BinaryQuotient.contract_poly.comp
    ((FloodClosure.restrictList_poly.comp (src.prod (pins.comp tags))).prod (links.comp tags))

attribute [local irreducible] binary in
private theorem work_poly : ComputableInPolyTime (fun p : Mixed => work p.1 p.2) M E :=
  listAppend' (fst E C) (AffineFrameConsequences.Compact.build_poly.comp (binary_poly.comp (snd E C)))

attribute [local irreducible] work evidence rewrite binary in
theorem blocked_poly : ComputableInPolyTime (fun p : Mixed => blocked p.1 p.2) M B := by
  let signs := evidence_poly.comp (work_poly.prod (snd E C))
  let source := fst C A
  let live := (snd C A).fst'
  let tags := (snd C A).snd'
  let out := TwoSAT.computableInPolyTime_solve.comp
    (binary_poly.comp (rewrite_poly.comp (source.prod tags)))
  exact (bool_or' (bool_not.comp live) (bool_not.comp out)).comp ((snd E C).prod signs)

attribute [local irreducible] blocked in
private theorem check_poly : ComputableInPolyTime (fun p : Input × Group => check p.1.1 p.1.2.1 p.2)
    (encPair Q G) B := by
  let data := fst Q G
  let cofactor := (snd Q G).snd'
  exact blocked_poly.comp (data.fst'.prod (listAppend' cofactor data.snd'.fst'))

attribute [local irreducible] check in
private theorem learn_poly : ComputableInPolyTime learn Q C :=
  (map (fst R C)).comp (filterWithInput
    (test := fun (p : Input) g => check p.1 p.2.1 g) (snd E (encPair C Gs)).snd' check_poly)

attribute [local irreducible] learn in
private theorem updated_poly : ComputableInPolyTime updated Q C :=
  listAppend' (snd E (encPair C Gs)).fst' learn_poly

attribute [local irreducible] setup updated finish in
theorem attempt_poly : ComputableInPolyTime attempt C O :=
  (computableInPolyTime_all_length_le 3).ite
    (finish_poly.comp (id'.prod (updated_poly.comp setup_poly))) (const none)

attribute [local irreducible] attempt Compact.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly attempt_poly Compact.solve_poly

theorem cofactorLayouts_poly : ComputableInPolyTime layouts C C :=
  layouts_poly

theorem fullCofactor_poly : ComputableInPolyTime (fun p : Rows × Rows × Row => full p.1 p.2.1 p.2.2)
    (encPair C (encPair C R)) C :=
  full_poly

#print axioms setup_poly
#print axioms evidence_poly
#print axioms rewrite_poly
#print axioms blocked_poly
#print axioms attempt_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient
