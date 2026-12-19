import ResidualConditionalHornGroupedAffineCheck

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 3300000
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
private abbrev P := encPair C (encPair Gs C)

theorem joint_poly : ComputableInPolyTime joint M E :=
  listAppend' (fst E C) (AffineFrameConsequences.hull_poly.comp (snd E C))

attribute [local irreducible] joint in
private theorem checks_poly : ComputableInPolyTime (fun p : Mixed × Group => checks p.1 p.2)
    (encPair M G) B := by
  let base := fst M G
  let ctx := listAppend' (snd M G).snd' base.snd'
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (joint_poly.comp (base.fst'.prod ctx)))

attribute [local irreducible] checks in
private theorem learn_poly : ComputableInPolyTime learn Q C := by
  let p := fst Q G
  let g := snd Q G
  let tested := checks_poly.comp ((p.fst'.prod p.snd'.fst').prod g)
  let selected := filterWithInput (test := fun (p : Input) g => checks (p.1,p.2.1) g)
    (snd E (encPair C Gs)).snd' tested
  exact (map (fst R C)).comp selected

attribute [local irreducible] Grouped.prepare Grouped.close AffineCertificate.extract in
theorem assemble_poly : ComputableInPolyTime assemble C Q := by
  let frame := snd E P
  let store := (Grouped.close_poly.comp frame).prod frame.snd'.fst'
  exact ((fst E P).prod store).comp (AffineCertificate.extract_poly.prod Grouped.prepare_poly)

attribute [local irreducible] learn in
private theorem updated_poly : ComputableInPolyTime updated Q C :=
  listAppend' (snd E (encPair C Gs)).fst' learn_poly

attribute [local irreducible] joint updated finish in
private theorem report_poly : ComputableInPolyTime (fun p : Rows × Input => report p.1 p.2)
    (encPair C Q) O := by
  let data := snd C Q
  let tests := XORSAT.computableInPolyTime_solve.comp (joint_poly.comp (data.fst'.prod data.snd'.fst'))
  let reply := finish_poly.comp ((fst C Q).prod (updated_poly.comp data))
  exact tests.ite reply (const (some false))

attribute [local irreducible] report assemble in
theorem attempt_poly : ComputableInPolyTime attempt C O :=
  (computableInPolyTime_all_length_le 3).ite (report_poly.comp (id'.prod assemble_poly)) (const none)

attribute [local irreducible] attempt Grouped.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly attempt_poly Grouped.solve_poly

#print axioms joint_poly
#print axioms assemble_poly
#print axioms attempt_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck
