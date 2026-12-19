import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSharedWord
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SharedWord

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots_poly narrow_poly narrow)

set_option maxRecDepth 19500
set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Gs := encList (encPair L encOracle)
private abbrev Ns := encList N
private abbrev PairName := encPair N N
private abbrev I := encPair N PairName
private abbrev W := encPair (encPair B B) (encPair B B)
private abbrev K := encPair PairName W
private abbrev Job := encPair Gs Ns
private abbrev Ticket := encPair Job K
private abbrev Merge := encPair N Ns
private abbrev Plans := encPair K Merge
private abbrev Verdict := encOption B

attribute [local irreducible] admissible fits masks in
theorem members_poly :
    ComputableInPolyTime (fun p : (List Report × List Nat) × Scope => members p.1.1 p.1.2 p.2)
      Ticket Ns := by
  let src := fst Ticket N
  let v := snd Ticket N
  let ix := v.prod src.snd'.fst'
  let required := masks_poly.comp (src.fst'.fst'.prod ix)
  let test (p : (List Report × List Nat) × Scope) (v : Nat) :=
    admissible (v,p.2.1) && fits (masks p.1.1 (v,p.2.1)) p.2.2
  have check : ComputableInPolyTime (fun p : ((List Report × List Nat) × Scope) × Nat => test p.1 p.2)
      (encPair Ticket N) B :=
    bool_and' (admissible_poly.comp ix) (fits_poly.comp (required.prod src.snd'.snd'))
  exact filterWithInput (test := test) (fst Job K).snd' check

attribute [local irreducible] members in
private theorem trial_poly :
    ComputableInPolyTime (fun p : (List Report × List Nat) × Scope => trial p.1.1 p.1.2 p.2)
      Ticket (encOption Plans) := by
  let grp := snd K Ns
  let plenty := unary_le' (const 2) ((length_list N).comp grp)
  let head := (headD (encA := N) 0).comp grp
  let rest := (ComputableInPolyTime.tail (encA := N)).comp grp
  let tuple := (fst K Ns).prod (head.prod rest)
  let output := plenty.ite ((optionSome Plans).comp tuple) (const none)
  exact (output.comp ((snd Job K).prod members_poly)).of_enc_eq (fun p => by
    unfold trial
    cases h : members p.1.1 p.1.2 p.2 with
    | nil => simp [h]
    | cons k tail => cases tail <;> simp [h])

private theorem trials_poly : ComputableInPolyTime trials Ns (encList K) := by
  let pair := encPair (encPair Ns N) N
  let stage := fst pair W
  let make := ((stage.fst'.snd').prod stage.snd').prod (snd pair W)
  let wordsAt := mapWithInput (f := fun (p : (List Nat × Nat) × Nat) w => ((p.1.2,p.2),w))
    (const (encOut := encList W) words) make
  let middle := flatMapWithInput (f := fun (p : List Nat × Nat) z => words.map (fun w => ((p.2,z),w)))
    (fst Ns N) wordsAt
  exact flatMapWithInput (f := fun (ns : List Nat) x => ns.flatMap (fun z => words.map (fun w => ((x,z),w))))
    id' middle

attribute [local irreducible] trials reports trial in
theorem discover_poly : ComputableInPolyTime discover F (encOption Plans) := by
  let data := reports_poly.prod pivots_poly
  let keys := trials_poly.comp (snd Gs Ns)
  exact (findSome_poly (offer := fun (p : List Report × List Nat) q => trial p.1 p.2 q) keys trial_poly).comp data

private theorem route_poly :
    ComputableInPolyTime (fun p : (Nat × List Nat) × Nat => route p.1.1 p.1.2 p.2)
      (encPair Merge N) N := by
  let src := fst (encPair Merge N) N
  let ask := snd (encPair Merge N) N
  let hits := anyWithInput (test := fun (p : (Nat × List Nat) × Nat) v => p.2 == v)
    (fst Merge N).snd' (beq src.snd' ask)
  exact (hits.ite (fst Merge N).fst' (snd Merge N)).of_enc_eq (fun p => by
    simp only [route,List.contains_eq_any_beq])

attribute [local irreducible] route in
theorem identify_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × List Nat) => identify p.1 p.2.1 p.2.2)
      (encPair F Merge) F := by
  let parent := fst (encPair Merge R) L
  let l := snd (encPair Merge R) L
  let named := route_poly.comp (parent.fst'.prod l.fst')
  let rename (p : (Nat × List Nat) × Clause') (lit : Literal Nat) := (route p.1.1 p.1.2 lit.1,lit.2)
  have literalTime : ComputableInPolyTime (fun p : ((Nat × List Nat) × Clause') × Literal Nat => rename p.1 p.2)
      (encPair (encPair Merge R) L) L := named.prod l.snd'
  let row := mapWithInput (f := rename) (snd Merge R) literalTime
  let atRow := (fst (encPair F Merge) R).snd'.prod (snd (encPair F Merge) R)
  let renameRow (p : Rows × (Nat × List Nat)) (r : Clause') := r.map (fun l => (route p.2.1 p.2.2 l.1,l.2))
  have rowTime : ComputableInPolyTime (fun p : (Rows × (Nat × List Nat)) × Clause' => renameRow p.1 p.2)
      (encPair (encPair F Merge) R) R := row.comp atRow
  exact mapWithInput (f := renameRow) (fst F Merge) rowTime

attribute [local irreducible] discover identify TwoAnchors.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let args := (fst F Plans).prod (snd F Plans).snd'
  let run (f : Rows) (p : Plan) := TwoAnchors.solve (identify f p.2.1 p.2.2)
  have backend : ComputableInPolyTime (fun p : Rows × Plan => run p.1 p.2)
      (encPair F Plans) Verdict := TwoAnchors.solve_poly.comp (identify_poly.comp args)
  let retry := optionElimWithInput (body := run)
    discover_poly (const none) backend
  let fallback := narrow_poly.ite retry (const none)
  let program := optionElimWithInput (body := fun (_ : Rows) b => some b)
    TwoAnchors.solve_poly fallback ((optionSome B).comp (snd F B))
  exact program.of_enc_eq (fun f => by
    unfold solve
    cases TwoAnchors.solve f
    · cases narrow f <;> cases discover f <;> simp
      rfl
    · rfl)

#print axioms members_poly
#print axioms discover_poly
#print axioms identify_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SharedWord
