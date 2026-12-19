import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Articulation (regions regions_poly)
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Edge greedyTree_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev K := encList N
private abbrev P := encPair L L
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev OptP := encOption P
private abbrev T := encPair R OptP
private abbrev Ts := encList T
private abbrev O := encOracle
private abbrev Q := encPair F N
private abbrev WithBad := encPair (encPair F F) N
private abbrev Verdict := encOption B

attribute [local irreducible] Peel.partner in
theorem endpoints_poly : ComputableInPolyTime endpoints R OptP := by
  let src := fst R L
  let l := snd R L
  let part := Peel.partner_poly.comp
    (l.prod ((ComputableInPolyTime.tail (encA := L)).comp src))
  let pick := optionMapWithInput (f := fun (p : Clause' × Literal Nat) k => (p.2,k))
    part ((fst (encPair R L) L).snd'.prod (snd (encPair R L) L))
  let run := optionElimWithInput (body := fun (r : Clause') l => (Peel.partner l r.tail).map (l,·))
    (ComputableInPolyTime.head? (encL := R) L) (const (encOut := OptP) none) pick
  exact run.of_enc_eq (fun r => by cases r <;> rfl)

attribute [local irreducible] endpoints in
theorem imprint_poly : ComputableInPolyTime imprint F Ts :=
  map (id'.prod endpoints_poly)

private theorem edge_poly : ComputableInPolyTime edge P E := (fst L L).fst'.prod (snd L L).fst'

private theorem oneEdge_poly :
    ComputableInPolyTime (fun (r : Entry) => (r.2.map edge).toList) T Es := by
  let here := optionMapWithInput (f := fun (_ : Entry) p => edge p) (snd R OptP)
    (edge_poly.comp (snd T P))
  let done := optionElimWithInput (body := fun (_ : Entry) e => [e]) here (const (encOut := Es) [])
    (cons' (snd T E) (const (encOut := Es) []))
  exact done.of_enc_eq (fun ⟨_,p⟩ => by cases p <;> rfl)

theorem edges_poly : ComputableInPolyTime edges Ts Es := by
  let output := (AutarkyProfile.dedup_poly E).comp
    (flatMapWithInput (f := fun (_ : List Entry) r => (r.2.map edge).toList) id'
      (oneEdge_poly.comp (snd Ts T)))
  exact output.of_enc_eq (fun r => by
    rw [edges,List.filterMap_eq_flatMap_toList]
    rfl)

private theorem tree_poly : ComputableInPolyTime tree Ts Es := greedyTree_poly.comp edges_poly

private theorem select_poly :
    ComputableInPolyTime (fun p : Edge × Entry => p.2.2.filter (fun k => edge k == p.1))
      (encPair E T) OptP := by
  let header := encPair E T
  let expected := (fst header P).fst'
  let candidate := snd header P
  let same := beq (edge_poly.comp candidate) expected
  let make := same.ite ((optionSome P).comp candidate) (const (encOut := OptP) none)
  let run := optionElimWithInput (body := fun (p : Edge × Entry) k => if edge k == p.1 then some k else none)
    (snd E T).snd' (const (encOut := OptP) none) make
  exact run.of_enc_eq (fun p => by cases p.2.2 <;> simp only [Option.filter,Option.elim])

attribute [local irreducible] edge in
theorem find_pair_poly :
    ComputableInPolyTime (fun p : List Entry × Edge => findPair p.1 p.2) (encPair Ts E) OptP := by
  let data := encPair Ts E
  let pick (p : List Entry × Edge) (r : Entry) := r.2.filter (fun k => edge k == p.2)
  have step : ComputableInPolyTime (fun p : (List Entry × Edge) × Entry => pick p.1 p.2)
      (encPair data T) OptP := select_poly.comp ((fst data T).snd'.prod (snd data T))
  exact findSome_poly (offer := pick) (fst Ts E) step

attribute [local irreducible] findPair Peel.pairRows tree in
theorem frame_poly : ComputableInPolyTime frame Ts F := by
  let out (rows : List Entry) (e : Edge) := (findPair rows e).elim [] (fun p => Peel.pairRows p.1 p.2)
  let branch (_ : List Entry × Edge) (j : Pair) := Peel.pairRows j.1 j.2
  have rowsTime : ComputableInPolyTime (fun p : (List Entry × Edge) × Pair => branch p.1 p.2)
      (encPair (encPair Ts E) P) F := Peel.pair_rows_poly.comp (snd (encPair Ts E) P)
  have step : ComputableInPolyTime (fun p : List Entry × Edge => out p.1 p.2) (encPair Ts E) F :=
    optionElimWithInput (body := branch) find_pair_poly (const (encOut := F) []) rowsTime
  exact flatMapWithInput (f := out) tree_poly step

attribute [local irreducible] ProjectedPins.Shared.check in
private theorem passes_poly :
    ComputableInPolyTime (fun p : Oracle × Option Pair => passes p.1 p.2) (encPair O OptP) B := by
  let source := encPair O OptP
  let p := snd source P
  let pins := cons' p.fst' (cons' (Peel.negate_poly.comp p.snd') (const (encOut := R) []))
  let body (p : Oracle × Option Pair) (k : Pair) := ProjectedPins.Shared.check p.1 [k.1,k.2.negate]
  have time : ComputableInPolyTime (fun p : (Oracle × Option Pair) × Pair => body p.1 p.2)
      (encPair source P) B := pins_poly.comp ((fst source P).fst'.prod pins)
  exact optionElimWithInput (body := body) (snd O OptP) (const (encOut := B) false) time

attribute [local irreducible] passes in
private theorem marked_poly :
    ComputableInPolyTime (fun p : List Entry × Oracle => marked p.1 p.2) (encPair Ts O) F := by
  let base := encPair Ts O
  let p := fst base T
  let e := snd base T
  let test (p : List Entry × Oracle) (r : Entry) := !passes p.2 r.2
  have steps : ComputableInPolyTime (fun p : (List Entry × Oracle) × Entry => test p.1 p.2)
      (encPair base T) B := bool_not.comp (passes_poly.comp (p.snd'.prod e.snd'))
  let kept := filterWithInput (test := test) (fst Ts O) steps
  exact (map (fst R OptP)).comp kept

attribute [local irreducible] imprint marked frame in
theorem bad_poly : ComputableInPolyTime bad F F :=
  let shared := _root_.CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build_poly.comp frame_poly
  (marked_poly.comp (id'.prod shared)).comp imprint_poly

attribute [local irreducible] regions TwoTerminal.localRows in
theorem qualified_poly :
    ComputableInPolyTime (fun p : (Rows × Rows) × Nat => qualified p.1.1 p.1.2 p.2)
      WithBad (encList K) := by
  let first := fst WithBad K
  let ctx := first.fst'.snd'.prod (snd WithBad K)
  let parties := regions_poly.comp ((fst (encPair F F) N).fst'.prod (snd (encPair F F) N))
  let test (p : (Rows × Rows) × Nat) (s : Names) := (TwoTerminal.localRows p.1.2 s).isEmpty
  have proof : ComputableInPolyTime (fun p : ((Rows × Rows) × Nat) × Names => test p.1 p.2)
      (encPair WithBad K) B := (listIsEmpty' R).comp (TwoTerminal.localRows_poly.comp ctx)
  exact filterWithInput (test := test) parties proof

attribute [local irreducible] qualified bad in
theorem areas_poly : ComputableInPolyTime areas F (encList K) := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst F F)
  let test (p : Rows × Rows) (v : Nat) := qualified p.1 p.2 v
  have proof : ComputableInPolyTime (fun p : (Rows × Rows) × Nat => test p.1 p.2)
      WithBad (encList K) := qualified_poly
  exact (flatMapWithInput (f := test) names proof).comp (id'.prod bad_poly)

attribute [local irreducible] areas in
theorem prepare_poly : ComputableInPolyTime prepare F F :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp areas_poly))

attribute [local irreducible] prepare SignedCover.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let first := SignedCover.solve_poly.comp prepare_poly
  let more := optionElimWithInput (body := fun (_ : Rows) b => some b)
    first SignedCover.solve_poly ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite more SignedCover.solve_poly).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · cases h : SignedCover.solve (prepare f) <;> simp [h])

#print axioms endpoints_poly
#print axioms edges_poly
#print axioms find_pair_poly
#print axioms frame_poly
#print axioms bad_poly
#print axioms qualified_poly
#print axioms areas_poly
#print axioms prepare_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest
