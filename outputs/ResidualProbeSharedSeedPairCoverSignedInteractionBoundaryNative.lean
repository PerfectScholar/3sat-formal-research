import ResidualProbeSharedSeedPairCoverSignedInteractionBoundarySearch
import ResidualProbeSharedSeedPairCoverSignedInteractionBridgeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FactoredRewrite.Partial.Closure
open Bridge (priceFromPlan)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup aliases_poly lookup_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair N (encPair N (encPair N N))
private abbrev T := encPair E P
private abbrev Ts := encRows
private abbrev Q := encQuery
private abbrev Parts := encPair Ts Ts
private abbrev PL := encPair Ns Ns
private abbrev C := encPair (encPair Ts E) Es
private abbrev J := encPair E (encPair Parts PL)
private abbrev OJ := encOption J
private abbrev OB := encOption B
private abbrev K := encPair C N

set_option maxHeartbeats 1250000

theorem ports_poly : ComputableInPolyTime ports E Ns :=
  cons' (fst N N) (cons' (snd N N) (const []))

private theorem away_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => away p.1 p.2)
    (encPair E N) B :=
  bool_not.comp (contains (ports_poly.comp (fst E N)) (snd E N))

theorem prepare_poly : ComputableInPolyTime (fun p : List Term × (Nat × Nat) => prepare p.1 p.2)
    (encPair Ts E) C := by
  let rows := fst Ts E
  let p := snd Ts E
  let interior := Pins.free_rows_poly.comp (rows.prod (ports_poly.comp p))
  exact (id' (encIn := encPair Ts E)).prod (aliases_poly.comp ((map (fst E P)).comp interior))

private theorem region_poly : ComputableInPolyTime (fun p : (Setup × Nat) × Nat => inRegion p.1.1 p.1.2 p.2)
    (encPair K N) B := by
  let k := fst K N
  let v := snd K N
  let apart := away_poly.comp (k.fst'.fst'.snd'.prod v)
  let label := lookup_poly.comp (k.fst'.snd'.prod v)
  exact bool_and' apart (beq label k.snd')

attribute [local irreducible] inRegion

theorem blocks_poly : ComputableInPolyTime (fun p : Setup × Nat => blocks p.1.1.1 (inRegion p.1 p.2))
    K Parts := by
  let q := fst K T
  let r := snd K T
  let left := region_poly.comp (q.prod r.fst'.fst')
  let right := region_poly.comp (q.prod r.fst'.snd')
  have touch : ComputableInPolyTime (fun p : (Setup × Nat) × Term => owns (inRegion p.1.1 p.1.2) p.2)
      (encPair K T) B := (bool_or' left right).of_enc_eq (fun _ => rfl)
  let list := (fst C N).fst'.fst'
  have inside : ComputableInPolyTime (fun p : Setup × Nat => p.1.1.1.filter (owns (inRegion p.1 p.2))) K Ts :=
    filterWithInput (test := fun (p : Setup × Nat) r => owns (inRegion p.1 p.2) r) list touch
  have outside : ComputableInPolyTime (fun p : Setup × Nat => p.1.1.1.filter fun r => !(owns (inRegion p.1 p.2) r))
      K Ts := filterWithInput (test := fun (p : Setup × Nat) r => !(owns (inRegion p.1 p.2) r)) list
        (bool_not.comp touch)
  exact inside.prod outside

theorem labels_poly : ComputableInPolyTime labels C Ns := by
  let c := fst C N
  let v := snd C N
  let candidates := names_poly.comp (fst (encPair Ts E) Es).fst'
  let eligible := away_poly.comp (c.fst'.snd'.prod v)
  have kept : ComputableInPolyTime (fun c : Setup => (names c.1.1).filter (away c.1.2)) C Ns :=
    filterWithInput (test := fun (c : Setup) v => away c.1.2 v) candidates eligible
  have gathered : ComputableInPolyTime (fun c : Setup => ((names c.1.1).filter (away c.1.2)).map (lookup c.2))
      C Ns := mapWithInput (f := fun (c : Setup) v => lookup c.2 v) kept (lookup_poly.comp (c.snd'.prod v))
  exact (AutarkyProfile.dedup_poly N).comp gathered

private theorem pick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Nat) × (List Term × List Term) => pick cap p.1 p.2)
      (encPair E Parts) OJ := by
  let ports := ports_poly.comp (fst E Parts)
  let kept := Pins.free_rows_poly.comp ((snd E Parts).fst'.prod ports)
  let pack := fst (encPair E Parts) PL
  let plan := snd (encPair E Parts) PL
  exact optionMapWithInput (f := fun (p : (Nat × Nat) × (List Term × List Term)) j => (p.1,p.2,j))
    ((Pins.locate_poly cap).comp kept) (pack.fst'.prod (pack.snd'.prod plan))

attribute [local irreducible] blocks pick prepare

theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Setup × Nat => offer cap p.1 p.2) K OJ :=
  (pick_poly cap).comp (((fst C N).fst'.snd').prod blocks_poly)

theorem seek_poly (cap : Nat) : ComputableInPolyTime (seek cap) C OJ :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := offer cap) labels_poly (offer_poly cap)

theorem pairs_poly : ComputableInPolyTime pairs Ns Es := by
  let stored := fst (encPair Ns N) N
  let v := snd (encPair Ns N) N
  have items : ComputableInPolyTime (fun p : List Nat × Nat => p.1.filter (fun v => p.2 < v))
      (encPair Ns N) Ns :=
    filterWithInput (test := fun (p : List Nat × Nat) (v : Nat) => decide (p.2 < v))
      (fst Ns N) (binary_lt' stored.snd' v)
  have bounded : ComputableInPolyTime (fun p : List Nat × Nat =>
      (p.1.filter fun v => p.2 < v).map fun v => (p.2,v)) (encPair Ns N) Es :=
    mapWithInput (f := fun (p : List Nat × Nat) v => (p.2,v)) items (stored.snd'.prod v)
  exact flatMapWithInput (f := fun (xs : List Nat) u => (xs.filter fun v => u < v).map fun v => (u,v))
    id' bounded

theorem find_job_poly (cap : Nat) : ComputableInPolyTime (findJob cap) Ts OJ :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := fun rows p => seek cap (prepare rows p))
    (pairs_poly.comp names_poly) ((seek_poly cap).comp prepare_poly)

private theorem selected_poly (x y : Bool) : ComputableInPolyTime (fun p => selected p x y) E Ns := by
  have l : ComputableInPolyTime (fun p : Nat × Nat => if x then [p.1] else []) E Ns :=
    (const (encIn := E) (encOut := B) x).ite (cons' (fst N N) (const [])) (const [])
  have r : ComputableInPolyTime (fun p : Nat × Nat => if y then [p.2] else []) E Ns :=
    (const (encIn := E) (encOut := B) y).ite (cons' (snd N N) (const [])) (const [])
  exact listAppend' l r

theorem fixed_rows_poly (x y : Bool) : ComputableInPolyTime (fun p : List Term × (Nat × Nat) =>
    fixedRows p.1 p.2 x y) (encPair Ts E) Ts := by
  let key := snd Ts E
  let input := ((fst Ts E).prod (ports_poly.comp key)).prod ((selected_poly x y).comp key)
  exact (Pins.pinned_rows_poly.comp input).of_enc_eq (fun _ => rfl)

attribute [local irreducible] priceFromPlan fixedRows

theorem output_poly (cap : Nat) : ComputableInPolyTime (output cap) J Ts := by
  let job := id' (encIn := J)
  let key := job.fst'
  let plan := job.snd'.snd'
  let ins := job.snd'.fst'.fst'
  let out := job.snd'.fst'.snd'
  let copy := ins.prod key
  have price (x y : Bool) : ComputableInPolyTime (fun j : Job =>
      priceFromPlan cap (fixedRows j.2.1.1 j.1 x y) j.2.2) J N :=
    ((Bridge.price_from_plan_poly cap).comp (((fixed_rows_poly x y).comp copy).prod plan)).of_enc_eq (fun _ => rfl)
  let table := (price false false).prod ((price true false).prod ((price false true).prod (price true true)))
  exact (cons' (key.prod table) out).of_enc_eq (fun _ => rfl)

attribute [local irreducible] output findJob

theorem step_poly (cap : Nat) : ComputableInPolyTime (step cap) Ts Ts :=
  optionElimWithInput (body := fun (_ : List Term) j => output cap j) (find_job_poly cap) id'
    ((output_poly cap).comp (snd Ts J))

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) Ts Ts := by
  let count := (length_list N).comp names_poly
  refine ComputableInPolyTime.iterate count id' (step_poly cap) Bridge.state_size_poly_bound ?_
  intro rows i _
  obtain ⟨len,weight,labels⟩ := iterate_bounds cap rows i
  exact Bridge.encoding_bound len weight labels

theorem preprocess_poly (cap : Nat) : ComputableInPolyTime (preprocess cap) Ts Ts :=
  (run_poly cap).comp (Factor.split_neutral_poly.comp merge_poly)

attribute [local irreducible] ComputableInPolyTime encList encPair Factor.solve preprocess in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) Q OB := by
  have query : ComputableInPolyTime (fun q : Query => (preprocess cap q.1,q.2)) Q Q :=
    (((preprocess_poly cap).comp (fst Ts N)).prod (snd Ts N)).of_enc_eq (fun _ => rfl)
  exact ((Factor.solve_poly cap).comp query).of_enc_eq (fun _ => rfl)

def atSource (cap : Nat) (v : VertexCoverInstance) : Option Bool :=
  if v.k ≤ v.graph.vertices.toFinset.card then
    attempt cap (Pins.coverRows (DoubleCover.Tie.FixedPoint.clean v.graph),v.k)
  else some false

theorem at_source_exact {cap : Nat} {v : VertexCoverInstance} {b : Bool}
    (answer : atSource cap v = some b) : b = true ↔ v ∈ VertexCover := by
  rw [DoubleCover.Tie.FixedPoint.source_exact]
  by_cases fit : v.k ≤ v.graph.vertices.toFinset.card
  · have yes : attempt cap (Pins.coverRows (DoubleCover.Tie.FixedPoint.clean v.graph),v.k) = some b := by
      simpa only [atSource,ite_eq_left fit] using answer
    exact ((attempt_exact yes).trans (Pins.cover_rows_exact _ _)).trans (and_iff_right fit).symm
  · have no : false = b := by
      simpa only [atSource,ite_eq_right fit,Option.some.injEq] using answer
    subst b
    exact iff_of_false (by decide) (fun yes => fit yes.1)

attribute [local irreducible] attempt Pins.coverRows in
theorem at_source_poly (cap : Nat) :
    ComputableInPolyTime (atSource cap) encVertexCoverInstance OB := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have budget : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have label : ComputableInPolyTime Graph.vertices encGraph Ns := by fun_prop
  let count := unary_to_binary.comp ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp (label.comp graph)))
  let cleaned := DoubleCover.Tie.FixedPoint.clean_poly.comp graph
  have request : ComputableInPolyTime (fun v => (Pins.coverRows (DoubleCover.Tie.FixedPoint.clean v.graph),v.k))
      encVertexCoverInstance Q := ((Pins.cover_rows_poly.comp cleaned).prod budget).of_enc_eq (fun _ => rfl)
  let run := (binary_le' budget count).ite ((attempt_poly cap).comp request) (const (some false))
  apply run.of_enc_eq
  intro q
  have same : q.graph.vertices.dedup.length = q.graph.vertices.toFinset.card := by
    rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simp only [atSource,Function.comp_apply,same,decide_eq_true_eq]

def first (cap : Nat) (f : CNF Nat) : Option Bool :=
  atSource cap (IndependentSet.toVertexCover (SAT.toIndependentSet f))

theorem first_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : first cap f = some b) :
    b = true ↔ f.Satisfiable :=
  (at_source_exact answer).trans ((IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _))

def fromSAT (cap : Nat) (f : CNF Nat) : Option Bool := (first cap f).orElse fun _ => Bridge.fromSAT cap f

theorem from_sat_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSAT cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : first cap f with
  | none => exact Bridge.from_sat_exact (by simpa [fromSAT,h] using answer)
  | some v =>
    have same : v = b := by simpa [fromSAT,h] using answer
    subst b
    exact first_exact h

theorem from_sat_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Bridge.fromSAT cap f = some b) : fromSAT cap f = some b := by
  cases h : first cap f with
  | none => simp [fromSAT,h,old]
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr ((first_exact h).trans (Bridge.from_sat_exact old).symm)
    simp [fromSAT,h,same]

attribute [local irreducible] ComputableInPolyTime encList encPair Bridge.fromSAT first in
theorem from_sat_poly (cap : Nat) : ComputableInPolyTime (fromSAT cap) encCNF OB := by
  let source := IndependentSet.computableInPolyTime_toVertexCover.comp SAT.computableInPolyTime_toIndependentSet
  have initial : ComputableInPolyTime (first cap) encCNF OB :=
    ((at_source_poly cap).comp source).of_enc_eq (fun _ => by unfold first; rfl)
  exact (BinaryTorsoPath.Mixed.orElse_poly initial (Bridge.from_sat_poly cap)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary
