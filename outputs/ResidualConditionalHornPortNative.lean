import ResidualConditionalHornPortDecision
import ResidualConditionalHornRegionalNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (signedNames shortWords_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SourceTorso (regions regions_poly boundary boundary_poly)
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev J := encPair C Ns
private abbrev Js := encList J
private abbrev P := encPair C C
private abbrev G := encPair C Js
private abbrev OC := encOption C
private abbrev O := encOption B
private abbrev Reports := encList OC

private theorem signed_names_poly : ComputableInPolyTime signedNames Ns (encList L) := by
  let v := snd Ns N
  let no := v.prod (const (encOut := B) false)
  let yes := v.prod (const (encOut := B) true)
  exact flatMapWithInput (f := fun (_ : Names) v => [(v,false),(v,true)]) id'
    (cons' no (cons' yes (const [])))

private theorem nodup_names_poly : ComputableInPolyTime (fun p : Names => decide p.Nodup) Ns B := by
  let len := length_list N
  apply (beq (len.comp (AutarkyProfile.dedup_poly N)) len).of_enc_eq
  intro p
  apply congrArg B
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun h => congrArg List.length (List.dedup_eq_self.mpr h),
    fun eq => ((List.dedup_sublist p).eq_of_length eq) ▸ List.nodup_dedup p⟩

theorem candidates_poly : ComputableInPolyTime candidates Ns C :=
  (filter (nodup_names_poly.comp (map (fst N B)))).comp ((shortWords_poly L 2).comp signed_names_poly)

attribute [local irreducible] candidates Regional.report Regional.finishReports in
theorem hull_poly :
    ComputableInPolyTime (fun j : Job => hull j.1 j.2) J OC := by
  let input := fst J R
  let pin := snd J R
  let reports := mapWithInput (f := fun (j : Job) pins => Regional.report j.1 pins)
    (candidates_poly.comp (snd C Ns)) (Regional.report_poly.comp (input.fst'.prod pin))
  exact Regional.finish_reports_poly.comp ((const (encOut := C) []).prod reports)

attribute [local irreducible] regions boundary CNF.distinctVars TwoTerminal.localRows in
theorem jobs_poly : ComputableInPolyTime jobs P Js := by
  let body := fst C Ns
  let scope := snd C Ns
  let input := fst J Ns
  let region := snd J Ns
  let slice := TwoTerminal.localRows_poly.comp (input.fst'.prod region)
  let ports := boundary_poly.comp (input.snd'.prod region)
  have each : ComputableInPolyTime (fun q : (Rows × Names) × Names =>
      (TwoTerminal.localRows q.1.1 q.2,boundary q.1.2 q.2)) (encPair J Ns) J :=
    (slice.prod ports).of_enc_eq (fun _ => rfl)
  have make : ComputableInPolyTime (fun q : Rows × Names =>
      (regions q.1).map (fun b => (TwoTerminal.localRows q.1 b,boundary q.2 b))) J Js :=
    mapWithInput (f := fun q b => (TwoTerminal.localRows q.1 b,boundary q.2 b))
      (regions_poly.comp body) each
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C C)
  exact make.comp ((snd C C).prod names)

attribute [local irreducible] hull Regional.finishReports in
theorem frame_poly : ComputableInPolyTime frame G OC := by
  have each : ComputableInPolyTime (fun q : Plan × Job => hull q.2.1 q.2.2) (encPair G J) OC :=
    (hull_poly.comp (snd G J)).of_enc_eq (fun _ => rfl)
  let reports := mapWithInput (f := fun (_ : Plan) j => hull j.1 j.2) (snd C Js) each
  exact Regional.finish_reports_poly.comp ((fst C Js).prod reports)

attribute [local irreducible] TwoSAT.assignment in
private theorem reads_poly :
    ComputableInPolyTime (fun p : Rows × Names => readPins p.2 (TwoSAT.assignment p.1)) J R := by
  let v := snd J N
  let bit := TwoSAT.computableInPolyTime_assignment.comp ((fst J N).fst'.prod v)
  exact mapWithInput (f := fun (p : Rows × Names) v => (v,TwoSAT.assignment p.1 v))
    (snd C Ns) (v.prod bit)

attribute [local irreducible] readPins CNF.restrictList Regional.decideRegion in
private theorem recheck_poly :
    ComputableInPolyTime (fun p : Rows × Job => recheck p.1 p.2) (encPair C J) O := by
  let board := fst C J
  let job := snd C J
  let pins := reads_poly.comp (board.prod job.snd')
  exact Regional.decide_region_poly.comp
    (SemanticSupport.FloodClosure.restrictList_poly.comp (job.fst'.prod pins))

attribute [local irreducible] recheck in
private theorem replay_poly :
    ComputableInPolyTime (fun p : Plan => replay p.1 p.2) G B := by
  let input := encPair G J
  let one := recheck_poly.comp ((fst G J).fst'.prod (snd G J))
  exact allWithInput (test := fun (p : Plan) j => recheck p.1 j == some true)
    (snd C Js) (beq one (const (encOut := O) (some true)))

attribute [local irreducible] TwoSAT.solve replay in
private theorem decide_frame_poly :
    ComputableInPolyTime (fun p : Plan => decideFrame p.1 p.2) G O :=
  (TwoSAT.computableInPolyTime_solve.comp (fst C Js)).ite
    (replay_poly.ite (const (some true)) (const none)) (const (some false))

attribute [local irreducible] decideFrame frame in
private theorem solve_plan_poly : ComputableInPolyTime solvePlan G O := by
  let frameInput := fst G C
  let model := (snd G C).prod frameInput.snd'
  exact (optionElimWithInput (body := fun (p : Plan) g => decideFrame g p.2)
    frame_poly (const none) (decide_frame_poly.comp model)).of_enc_eq (fun p => by
      unfold solvePlan
      cases frame p <;> rfl)

attribute [local irreducible] partition jobs solvePlan in
theorem run_poly : ComputableInPolyTime run C O := by
  let prepare := ((fst C C).prod jobs_poly).comp Regional.partition_poly
  exact (computableInPolyTime_all_length_le 3).ite (solve_plan_poly.comp prepare) (const none)

attribute [local irreducible] run Regional.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly run_poly Regional.solve_poly

#print axioms candidates_poly
#print axioms hull_poly
#print axioms jobs_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts
