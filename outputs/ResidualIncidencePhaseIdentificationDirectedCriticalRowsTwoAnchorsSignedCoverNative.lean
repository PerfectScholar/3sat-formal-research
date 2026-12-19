import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverEntry
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverCoverNative
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSharedWordNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots_poly narrow_poly narrow)

set_option maxRecDepth 19500
set_option maxHeartbeats 3300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev F := encCNF
private abbrev Gs := encList (encPair L encOracle)
private abbrev Ns := encList N
private abbrev A := encPair N N
private abbrev W := encPair (encPair B B) (encPair B B)
private abbrev Wd := encList W
private abbrev S := encPair W B
private abbrev C := encPair N (encList S)
private abbrev Cs := encList C
private abbrev E := encPair N S
private abbrev Es := encList E
private abbrev Ts := encList (encPair N L)
private abbrev Ch := encPair Wd Es
private abbrev P := encPair A Ch
private abbrev Job := encPair Gs Ns
private abbrev Verdict := encOption B

private theorem leader_poly :
    ComputableInPolyTime (fun p : List Selection × Word => leader p.1 p.2) (encPair Es W) (encOption E) := by
  let ctx := encPair Es W
  let atE := snd ctx E
  let named := atE.snd'.fst'
  let test (p : List Selection × Word) (s : Selection) := s.2.1 == p.2
  have time : ComputableInPolyTime (fun p : (List Selection × Word) × Selection => test p.1 p.2)
      (encPair ctx E) B := beq named (fst ctx E).snd'
  exact findWithInput (test := test) (fst Es W) time

attribute [local irreducible] leader in
private theorem address_poly :
    ComputableInPolyTime (fun p : List Selection × Selection => address p.1 p.2) (encPair Es E) L := by
  let ctx := encPair Es E
  let s := snd Es E
  let first := leader_poly.comp ((fst Es E).prod s.snd'.fst')
  let r := snd ctx E
  let polarity := bool_xor.comp (r.snd'.snd'.prod (fst ctx E).snd'.snd'.snd')
  let shape (p : List Selection × Selection) (r : Selection) := (r.1,r.2.2 ^^ p.2.2.2)
  have time : ComputableInPolyTime (fun p : (List Selection × Selection) × Selection => shape p.1 p.2)
      (encPair ctx E) L := r.fst'.prod polarity
  exact optionGetDWithInput (optionMapWithInput (f := shape) first time) (s.fst'.prod (const false))

attribute [local irreducible] address in
private theorem table_poly : ComputableInPolyTime table Es Ts := by
  let store (ss : List Selection) (s : Selection) : Directed.Rule := (s.1,address ss s)
  have time : ComputableInPolyTime (fun p : List Selection × Selection => store p.1 p.2)
      (encPair Es E) (encPair N L) := (snd Es E).fst'.prod address_poly
  exact mapWithInput (f := store) id' time

attribute [local irreducible] table in
theorem rewrite_poly :
    ComputableInPolyTime (fun p : Rows × List Selection => rewrite p.1 p.2) (encPair F Es) F :=
  Directed.table_rewrite_poly.comp ((table_poly.comp (snd F Es)).prod (fst F Es))

attribute [local irreducible] cards minimum assign in
private theorem plan_poly :
    ComputableInPolyTime (fun p : (List Report × List Nat) × Anchors => plan p.1.1 p.1.2 p.2)
      (encPair Job A) (encOption Ch) := by
  let chosen := snd Cs Wd
  let left := (length_list W).comp chosen
  let right := (length_list C).comp (fst Cs Wd)
  let test := unary_lt' left right
  let sent := (optionSome Ch).comp (chosen.prod assign_poly)
  let check := (test.ite sent (const none)).comp ((id'.prod minimum_poly).comp cards_poly)
  exact check.of_enc_eq (fun p => by unfold plan; simp [Function.comp_def])

private theorem pairs_poly : ComputableInPolyTime pairs Ns (encList A) := by
  let decorate := mapWithInput (f := fun (q : List Nat × Nat) v => (q.2,v))
    (fst Ns N) ((fst (encPair Ns N) N).snd'.prod (snd (encPair Ns N) N))
  exact flatMapWithInput (f := fun (ns : List Nat) a => ns.map fun b => (a,b)) id' decorate

attribute [local irreducible] plan pairs reports in
theorem discover_poly : ComputableInPolyTime discover F (encOption P) := by
  let ctx := encPair Job A
  let tryPair (p : List Report × List Nat) (a : Anchors) := (plan p.1 p.2 a).map (a,·)
  have step : ComputableInPolyTime (fun p : (List Report × List Nat) × Anchors => tryPair p.1 p.2)
      ctx (encOption P) :=
    optionMapWithInput (f := fun (p : (List Report × List Nat) × Anchors) c => (p.2,c))
      plan_poly ((fst ctx Ch).snd'.prod (snd ctx Ch))
  let scan := findSome_poly (offer := tryPair) (pairs_poly.comp (snd Gs Ns)) step
  exact scan.comp (reports_poly.prod pivots_poly)

attribute [local irreducible] discover rewrite SharedWord.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let run (f : Rows) (p : Plan) := SharedWord.solve (rewrite f p.2.2)
  let source := (fst F P).prod (snd F P).snd'.snd'
  have again : ComputableInPolyTime (fun p : Rows × Plan => run p.1 p.2) (encPair F P) Verdict :=
    SharedWord.solve_poly.comp (rewrite_poly.comp source)
  let more := optionElimWithInput (body := run) discover_poly (const none) again
  let fallback := narrow_poly.ite more (const none)
  let program := optionElimWithInput (body := fun (_ : Rows) b => some b)
    SharedWord.solve_poly fallback ((optionSome B).comp (snd F B))
  exact program.of_enc_eq (fun f => by
    unfold solve
    cases SharedWord.solve f
    · cases narrow f <;> cases discover f <;> simp
      rfl
    · rfl)

#print axioms rewrite_poly
#print axioms discover_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover
