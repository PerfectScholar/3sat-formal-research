import ResidualScopeGuardUnitEntry

/-! A fixed-polynomial implementation charging every group certificate and its expanded rows. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardUnits

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.PinSummary.ClauseHull.Formula (unitPins)
open GuardComponents (Block Query)

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encList (encPair R R)
private abbrev Q := encPair C (encList N)
private abbrev O := encOption B
private abbrev OC := encOption C
private abbrev ReportEnc := encPair B C
private abbrev Reports := encList ReportEnc
private abbrev Test := encPair (encPair C C) R
private abbrev Saved := encPair Test R

private theorem units_poly : ComputableInPolyTime unitPins R C := by
  have singleton : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  exact map singleton

private theorem guardedUnits_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => guardedUnits p.1 p.2)
    (encPair R R) C := by
  let input := encPair R R
  let singleton := cons' (snd input L) (const (encOut := R) [])
  let row := listAppend' (fst input L).fst' singleton
  exact mapWithInput (f := fun (p : Clause Nat × Clause Nat) l => p.1 ++ [l]) (snd R R) row

private theorem checkedUnits_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × CNF Nat) × Clause Nat) × Clause Nat => checkedUnits p.1.1.1 p.1.1.2 p.1.2 p.2)
    Saved ReportEnc := by
  let f := fst Test R
  let pins := snd Test R
  let constrained := listAppend' f.fst'.fst' (units_poly.comp pins)
  let agrees := SemanticMinorityGuards.equivalent_poly.comp (f.fst'.snd'.prod constrained)
  let emitted := guardedUnits_poly.comp (f.snd'.prod pins)
  exact agrees.prod emitted

set_option maxHeartbeats 650000 in
theorem inspect_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => inspect p.1.1 p.1.2 p.2)
    Test ReportEnc := by
  let bp := fst C C
  let gp := snd C C
  let context := (bp.prod (listAppend' bp gp)).comp (fst (encPair C C) R)
  let pack := context.prod (snd (encPair C C) R)
  let owns := fst (encPair C C) R
  let pins := ForcedBatch.forced_poly.comp owns.snd'
  let yes := checkedUnits_poly.comp ((id' (encIn := Test)).prod pins)
  let no := (const (encOut := B) true).prod (cons' (snd (encPair C C) R) (const []))
  let solve := TwoSAT.computableInPolyTime_solve.comp owns.snd'
  exact ((solve.ite yes no).comp pack).of_enc_eq (fun _ => rfl)

private theorem group_poly :
    ComputableInPolyTime (fun p : Block × Clause Nat => group p.1 p.2) (encPair T R) C := by
  let row := encPair R R
  let ctx := fst (encPair T R) row
  let candidate := snd (encPair T R) row
  have filtered := filterWithInput (test := fun (p : Block × Clause Nat) (r : GuardComponents.Row) => r.1 == p.2)
    (fst T R) (beq candidate.fst' ctx.snd')
  exact (map (snd R R)).comp filtered

private theorem background_poly : ComputableInPolyTime background T C :=
  group_poly.comp ((id' (encIn := T)).prod (const (encOut := R) []))

private theorem reports_poly : ComputableInPolyTime (fun p : Block × CNF Nat => reports p.1 p.2) (encPair T C) Reports := by
  let e := encPair T C
  let row := snd e R
  let ctx := fst e R
  let guards := group_poly.comp (ctx.fst'.prod row)
  let inspection := inspect_poly.comp ((ctx.snd'.prod guards).prod row)
  exact mapWithInput (f := fun (p : Block × CNF Nat) k => inspect p.2 (group p.1 k) k)
    (GuardComponents.keys_poly.comp (fst T C)) inspection

private theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × List Report => finish p.1 p.2) (encPair C Reports) OC := by
  let packed := encPair C Reports
  let report := snd packed ReportEnc
  let originals := snd C Reports
  let all := allWithInput (test := fun (_ : CNF Nat × List Report) p => p.1) originals report.fst'
  let rows := flatMapWithInput (f := fun (_ : CNF Nat × List Report) p => p.2) originals report.snd'
  exact all.ite ((optionSome C).comp (listAppend' (fst C Reports) rows)) (const none)

set_option maxHeartbeats 650000 in
theorem rewriteBlock_poly : ComputableInPolyTime rewriteBlock T OC := by
  have wide := GuardGroups.guardNarrow_poly.comp (map (snd R R))
  have pack : ComputableInPolyTime (fun b : Block => (b,background b)) T (encPair T C) :=
    (id' (encIn := T)).prod background_poly
  have withBackground : ComputableInPolyTime
      (fun p : Block × CNF Nat => finish p.2 (reports p.1 p.2)) (encPair T C) OC :=
    finish_poly.comp ((snd T C).prod reports_poly)
  exact (wide.ite (withBackground.comp pack) (const (encOut := OC) none)).of_enc_eq (fun _ => rfl)

theorem rewrite_poly : ComputableInPolyTime rewrite Q OC := rewriteBlock_poly.comp GuardComponents.splitRows_poly

set_option maxHeartbeats 650000 in
theorem run_poly : ComputableInPolyTime run Q O := by
  have first := optionElimWithInput (body := fun (_ : Query) c => GuardGroups.finishBinary c) rewrite_poly
    (const (encOut := O) none) (GuardGroups.finishBinary_poly.comp (snd Q C))
  have scan : ComputableInPolyTime (fun q : Query => (rewrite q).bind GuardGroups.finishBinary) Q O :=
    first.of_enc_eq (fun q => by cases rewrite q <;> rfl)
  have prefer := optionElimWithInput (body := fun (_ : Query) b => some b) scan GuardComponents.run_poly
    ((optionSome B).comp (snd Q B))
  exact prefer.of_enc_eq (fun q => by cases h : (rewrite q).bind GuardGroups.finishBinary <;> simp [run,h])

end CanonicalResidual.PinSummary.ExteriorScope.GuardUnits
