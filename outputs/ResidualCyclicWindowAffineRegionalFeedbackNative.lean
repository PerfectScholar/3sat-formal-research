import ResidualCyclicWindowAffineRegionalFeedbackRounds

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 3600000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime ProjectedCut.project

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev J := encList K
private abbrev F := encCNF
private abbrev Row := BatchBinary.encRow
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev O := GuardImplicationTable.encOracle
private abbrev C := encPair F O
private abbrev P := encPair S (encPair K F)
private abbrev W := encPair F (encPair J B)
private abbrev L := encPair J F
private abbrev Opt := encOption F
private abbrev ReportCode := encPair K Opt
private abbrev Reports := encList ReportCode
private abbrev WorkIn := encPair P W
private abbrev Out := encOption B

private theorem augment_poly :
    ComputableInPolyTime (fun p : Context × (State × Names) => augment p.1 p.2.1 p.2.2)
      (encPair C (encPair S K)) S := by
  let data := snd C (encPair S K)
  let proj := ProjectedCut.project_poly.comp ((fst C (encPair S K)).prod data.snd')
  exact data.fst'.fst'.prod (listAppend' data.fst'.snd' proj)

attribute [local irreducible] augment BinarySite.direct in
theorem summarize_poly :
    ComputableInPolyTime (fun p : Context × (State × Names) => summarize p.1 p.2.1 p.2.2)
      (encPair C (encPair S K)) Opt :=
  BinarySite.direct_poly.comp (augment_poly.prod (snd C (encPair S K)).snd')

attribute [local irreducible] summarize Site.piece Ports.boundary in
private theorem readSite_poly :
    ComputableInPolyTime (fun p : (Plan × Context) × Names => readSite p.1.1 p.1.2 p.2)
      (encPair (encPair P C) K) Opt := by
  let d := fst (encPair P C) K
  let b := snd (encPair P C) K
  let localModel :=
    CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.piece_poly.comp
      (d.fst'.fst'.prod b)
  let ports := Ports.boundary_poly.comp (d.fst'.snd'.fst'.prod b)
  exact summarize_poly.comp (d.snd'.prod (localModel.prod ports))

attribute [local irreducible] readSite GuardImplicationTable.build in
theorem reports_poly : ComputableInPolyTime (fun p : Plan × Work => reports p.1 p.2) WorkIn Reports := by
  let w := snd P W
  let done_ := w.fst'.prod (GuardImplicationTable.build_poly.comp w.fst')
  let input := encPair P C
  let collect := mapWithInput (f := fun (p : (Plan × Context) × List Names) b => (b,readSite p.1.1 p.1.2 b))
    (snd input J) ((snd (encPair input J) K).prod
      (readSite_poly.comp ((fst (encPair input J) K).fst'.prod (snd (encPair input J) K))))
  exact collect.comp (((fst P W).prod done_).prod w.snd'.fst')

private theorem pending_poly : ComputableInPolyTime pending Reports J :=
  (map (fst K Opt)).comp (filter (bool_not.comp (optionIsSome (snd K Opt))))

private theorem learned_poly : ComputableInPolyTime learned Reports F := by
  have read : ComputableInPolyTime (fun p : List Report × Report => p.2.2.getD ([] : CNF Nat))
      (encPair Reports ReportCode) F :=
    optionGetDWithInput (snd Reports ReportCode).snd' (const ([] : CNF Nat))
  exact flatMapWithInput (f := fun (_ : List Report) (r : Report) => r.2.getD ([] : CNF Nat)) id' read

private theorem reduce_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => reduce p.1 p.2) (encPair F F) F :=
  filterWithInput (test := fun (p : CNF Nat × CNF Nat) c => p.2.contains c)
    (fst F F) (contains (fst (encPair F F) Row).snd' (snd (encPair F F) Row))

attribute [local irreducible] pending learned reduce in
private theorem update_poly : ComputableInPolyTime (fun p : (Plan × Work) × List Report => update p.1.1 p.1.2 p.2)
    (encPair WorkIn Reports) W := by
  let old := (fst WorkIn Reports).snd'
  let rs := snd WorkIn Reports
  let todo := pending_poly.comp rs
  let active := old.snd'.fst'
  let less := unary_lt' ((length_list K).comp todo) ((length_list K).comp active)
  let more := listAppend' old.fst' (learned_poly.comp rs)
  let bank := (fst WorkIn Reports).fst'.snd'.snd'
  let fresh := (reduce_poly.comp (bank.prod more)).prod (todo.prod (const (encOut := B) false))
  apply (less.ite fresh (old.fst'.prod (active.prod (const (encOut := B) true)))).of_enc_eq
  intro p
  by_cases h : (pending p.2).length < p.1.2.2.1.length <;> simp [update,h]

attribute [local irreducible] reports update in
theorem advance_poly : ComputableInPolyTime (fun p : Plan × Work => advance p.1 p.2) WorkIn W := by
  let w := snd P W
  let skip := bool_or' w.snd'.snd' ((listIsEmpty' K).comp w.snd'.fst')
  exact skip.ite w (update_poly.comp ((id' (encIn := WorkIn)).prod reports_poly))

attribute [local irreducible] reports pending learned reduce in
theorem advance_size (p : Plan) (w : Work) :
    (W (advance p w)).length ≤ (W w).length + 2 * (F p.2.2).length := by
  unfold advance update
  split
  · omega
  · dsimp only
    split
    · have rows : (F (reduce p.2.2 (w.1 ++ learned (reports p w)))).length ≤ (F p.2.2).length :=
        length_encList_sublist Row (by unfold reduce; exact List.filter_sublist)
      have todo : (J (pending (reports p w))).length ≤ (J w.2.1).length :=
        length_encList_sublist K (by unfold reports; exact pending_sublist _ _)
      simp only [length_encPair,encBool_apply,List.length_cons,List.length_nil]
      omega
    · cases w.2.2 <;> simp [encBool_apply]

attribute [local irreducible] advance in
theorem iterate_poly : ComputableInPolyTime (fun p : Plan × Work => iterate p.1 p.2) WorkIn W := by
  let p := fst P W
  let w := snd P W
  let count := (length_list K).comp w.snd'.fst'
  let cap := (PolyBounded.const 2).mul (p.snd'.snd'.polyBounded_length)
  exact iterateWith_of_bounded_growth (step := advance) p count w advance_poly cap
    (fun p w => advance_size p.1 w)

private theorem plan_poly : ComputableInPolyTime (fun p : State × (List Names × CNF Nat) => makePlan p.1 p.2)
    (encPair S L) P := by
  let src := fst S L
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd S L).snd'
  exact src.prod (names.prod (GuardPrivate.catalog_poly.comp names))

private theorem initial_poly : ComputableInPolyTime initial L W :=
  (snd J F).prod ((fst J F).prod (const (encOut := B) false))

attribute [local irreducible] iterate makePlan initial Site.layout in
theorem run_poly : ComputableInPolyTime run S W := by
  let setup :=
    CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.layout_poly
  exact iterate_poly.comp ((plan_poly.comp ((id' (encIn := S)).prod setup)).prod
    (initial_poly.comp setup))

attribute [local irreducible] GuardImplicationTable.build in
theorem finish_poly : ComputableInPolyTime finish W Out := by
  let dead := (GuardImplicationTable.build_poly.comp (fst F (encPair J B))).fst'
  let empty := (listIsEmpty' K).comp (snd F (encPair J B)).fst'
  exact dead.ite (const (some false)) (empty.ite (const (some true)) (const none))

attribute [local irreducible] run finish XORSAT.solve in
theorem decideState_poly : ComputableInPolyTime decideState S Out := by
  let thin := (computableInPolyTime_all_length_le 2).comp (snd G F)
  let live := XORSAT.computableInPolyTime_solve.comp (fst G F)
  exact thin.ite (live.ite (finish_poly.comp run_poly) (const (some false))) (const none)

#print axioms summarize_poly
#print axioms advance_poly
#print axioms advance_size
#print axioms iterate_poly
#print axioms decideState_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback
