import ResidualConditionalHornGroupedAffineQuotientExact
import ResidualConditionalHornGroupedAffineQuotientNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (encEdges)
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev E := XORSAT.encoding
private abbrev G := encPair R C
private abbrev Gs := encList G
private abbrev M := encPair E C
private abbrev Q := encPair E (encPair C Gs)
private abbrev A := encPair B encEdges
private abbrev S := encPair B C
private abbrev V := encPair R O
private abbrev Vs := encList V
private abbrev F := encPair C (encPair C Vs)

attribute [local irreducible] binary in
private theorem work_poly : ComputableInPolyTime (fun p : Mixed => work p.1 p.2) M E :=
  listAppend' (fst E C) (AffineFrameConsequences.Compact.build_poly.comp (binary_poly.comp (snd E C)))

attribute [local irreducible] work evidence rewrite in
theorem summary_poly : ComputableInPolyTime (fun p : Mixed => summary p.1 p.2) M S := by
  let facts := evidence_poly.comp (work_poly.prod (snd E C))
  let active := (snd C A).fst'
  let tags := (snd C A).snd'
  let board := rewrite_poly.comp ((fst C A).prod tags)
  exact (active.prod board).comp ((snd E C).prod facts)

attribute [local irreducible] binary in
private theorem inspectBoard_poly : ComputableInPolyTime inspectBoard S O := by
  let short := TwoSAT.computableInPolyTime_solve.comp (binary_poly.comp (snd B C))
  let no := bool_or' (bool_not.comp (fst B C)) (bool_not.comp short)
  let thin := (computableInPolyTime_all_length_le 2).comp (snd B C)
  exact no.ite (const (some false)) (thin.ite (const (some true)) (const none))

attribute [local irreducible] summary inspectBoard in
theorem inspect_poly : ComputableInPolyTime (fun p : Mixed => inspect p.1 p.2) M O :=
  inspectBoard_poly.comp summary_poly

attribute [local irreducible] inspect in
theorem scan_poly : ComputableInPolyTime scan Q Vs := by
  let input := fst Q G
  let entry := snd Q G
  let rows := listAppend' entry.snd' input.snd'.fst'
  let tested := inspect_poly.comp (input.fst'.prod rows)
  exact mapWithInput
    (f := fun (p : Input) (g : Group) => (g.1,inspect p.1 (g.2 ++ p.2.1)))
    (snd E (encPair C Gs)).snd' (entry.fst'.prod tested)

private theorem accepts_poly : ComputableInPolyTime accepts V B :=
  beq (snd R O) (const (some true))

private theorem rejects_poly : ComputableInPolyTime rejects V B :=
  beq (snd R O) (const (some false))

attribute [local irreducible] rejects in
private theorem denials_poly : ComputableInPolyTime denials Vs C :=
  (map (fst R O)).comp (filter rejects_poly)

attribute [local irreducible] accepts denials finish in
private theorem route_poly : ComputableInPolyTime (fun p : Rows × Rows × Votes => route p.1 p.2.1 p.2.2) F O := by
  let votes := (snd C (encPair C Vs)).snd'
  have yes : ComputableInPolyTime (fun v : Votes => v.any accepts) Vs B :=
    anyWithInput (test := fun (_ : Votes) v => accepts v) id' (accepts_poly.comp (snd Vs V))
  let facts := listAppend' (snd C (encPair C Vs)).fst' (denials_poly.comp votes)
  exact (yes.comp votes).ite (const (some true)) (finish_poly.comp ((fst C (encPair C Vs)).prod facts))

attribute [local irreducible] setup scan route in
theorem attempt_poly : ComputableInPolyTime attempt C O := by
  let data := snd C Q
  let routeInput := (fst C Q).prod (data.snd'.fst'.prod (scan_poly.comp data))
  exact (computableInPolyTime_all_length_le 3).ite
    (route_poly.comp (routeInput.comp (id'.prod setup_poly))) (const none)

attribute [local irreducible] attempt Compact.solve in
theorem solve_poly : ComputableInPolyTime solve C O :=
  orElse_poly attempt_poly Compact.solve_poly

#print axioms summary_poly
#print axioms inspect_poly
#print axioms scan_poly
#print axioms attempt_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor
