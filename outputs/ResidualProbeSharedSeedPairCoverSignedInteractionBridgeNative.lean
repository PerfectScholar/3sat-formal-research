import ResidualProbeSharedSeedPairCoverSignedInteractionBridgeRepeat
import ResidualProbeSharedSeedPairCoverSignedInteractionFactorNative
import ResidualBinaryTorsoPathActual

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge

open FactoredRewrite.Partial.Closure
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup aliases_poly lookup_poly)
open TwoPortPrices (Prices atMask)

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev P := encPair N (encPair N (encPair N N))
private abbrev T := encPair E P
private abbrev Ts := encRows
private abbrev Q := encQuery
private abbrev PlanCode := encPair Ns Ns
private abbrev Parts := encPair Ts Ts
private abbrev J := encPair T (encPair Parts PlanCode)
private abbrev OJ := encOption J
private abbrev OB := encOption B
private abbrev CutCode := encPair (encPair Ts Es) T

set_option maxHeartbeats 1400000

theorem without_link_poly :
    ComputableInPolyTime (fun p : List Term × (Nat × Nat) => withoutLink p.1 p.2) (encPair Ts E) Ts := by
  let stored := fst (encPair Ts E) T
  let r := snd (encPair Ts E) T
  exact filterWithInput (test := fun (p : List Term × (Nat × Nat)) r => !(r.1 == p.2))
    (fst Ts E) (bool_not.comp (beq r.fst' stored.snd'))

private abbrev SideCode := encPair (encPair Ts Es) N

theorem sides_poly :
    ComputableInPolyTime (fun p : (List Term × Edges) × Nat => sides p.1.1 p.1.2 p.2) SideCode Parts := by
  let p := fst SideCode T
  let r := snd SideCode T
  let table := p.fst'.snd'
  let label := lookup_poly.comp (table.prod p.snd')
  let rowLabel := lookup_poly.comp (table.prod r.fst'.fst')
  have inside : ComputableInPolyTime (fun q : ((List Term × Edges) × Nat) × Term =>
      insideSide q.1.1.2 q.1.2 q.2) (encPair SideCode T) B :=
    (beq rowLabel label).of_enc_eq (fun _ => rfl)
  let band := (fst (encPair Ts Es) N).fst'
  have l : ComputableInPolyTime (fun p : (List Term × Edges) × Nat =>
      p.1.1.filter (insideSide p.1.2 p.2)) SideCode Ts :=
    filterWithInput (test := fun (p : (List Term × Edges) × Nat) (r : Term) => insideSide p.1.2 p.2 r)
      band inside
  have r : ComputableInPolyTime (fun p : (List Term × Edges) × Nat =>
      p.1.1.filter fun r => !(insideSide p.1.2 p.2 r)) SideCode Ts :=
    filterWithInput (test := fun (p : (List Term × Edges) × Nat) (r : Term) => !(insideSide p.1.2 p.2 r))
      band (bool_not.comp inside)
  exact l.prod r

private theorem reverse_link_poly : ComputableInPolyTime reverseLink T T := by
  let row := id' (encIn := T)
  let t := row.snd'
  exact (row.fst'.snd'.prod row.fst'.fst').prod (t.fst'.prod (t.snd'.snd'.fst'.prod (t.snd'.fst'.prod t.snd'.snd'.snd')))

theorem pick_side_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Term × (List Term × List Term) => pickSide cap p.1 p.2)
      (encPair T Parts) OJ := by
  let key := fst (encPair T Parts) PlanCode
  let plan := snd (encPair T Parts) PlanCode
  let selected := (Pins.locate_poly cap).comp (snd T Parts).fst'
  exact optionMapWithInput (f := fun (p : Term × (List Term × List Term)) plan => (p.1,p.2,plan))
    selected (key.fst'.prod (key.snd'.prod plan))

attribute [local irreducible] sides pickSide reverseLink

theorem seek_with_poly (cap : Nat) : ComputableInPolyTime (seekWith cap) CutCode OJ := by
  let p := id' (encIn := CutCode)
  let link := p.snd'
  let u := link.fst'.fst'
  let v := link.fst'.snd'
  let table := p.fst'.snd'
  let same := beq (lookup_poly.comp (table.prod u)) (lookup_poly.comp (table.prod v))
  let left := (pick_side_poly cap).comp (link.prod (sides_poly.comp (p.fst'.prod u)))
  let right := (pick_side_poly cap).comp ((reverse_link_poly.comp link).prod (sides_poly.comp (p.fst'.prod v)))
  have proceed : ComputableInPolyTime (fun c : CutContext =>
      (pickSide cap c.2 (sides c.1.1 c.1.2 c.2.1.1)).orElse fun _ =>
        pickSide cap (reverseLink c.2) (sides c.1.1 c.1.2 c.2.1.2)) CutCode OJ :=
    (optionElimWithInput (body := fun (_ : CutContext) job => some job) left right
      ((optionSome J).comp (snd CutCode J))).of_enc_eq (fun c => by
        cases h : pickSide cap c.2 (sides c.1.1 c.1.2 c.2.1.1) <;> simp [h])
  exact (same.ite (const none) proceed).of_enc_eq (fun c => by
    by_cases h : lookup c.1.2 c.2.1.1 = lookup c.1.2 c.2.1.2 <;> simp [seekWith,h])

attribute [local irreducible] seekWith withoutLink

theorem offer_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Term × (Nat × Nat) => offer cap p.1 p.2) (encPair Ts E) OJ := by
  let table := aliases_poly.comp (map (fst E P))
  let context := ((id' (encIn := Ts)).prod table).comp without_link_poly
  let link := (snd Ts E).prod (sum_tables_poly.comp by_key_poly)
  exact (seek_with_poly cap).comp (context.prod link)

theorem find_job_poly (cap : Nat) : ComputableInPolyTime (findJob cap) Ts OJ :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := offer cap) (map (fst E P)) (offer_poly cap)

private theorem unary_poly :
    ComputableInPolyTime (fun p : Nat × (Nat × Nat) => unary p.1 p.2.1 p.2.2) (encPair N E) T := by
  let v := fst N E
  let p := snd N E
  let z := const (encIn := encPair N E) (encOut := N) 0
  exact (v.prod v).prod (p.fst'.prod (z.prod (z.prod p.snd')))

private theorem on_endpoint_poly (bit : Bool) :
    ComputableInPolyTime (fun r : Term => onEndpoint r bit) T T := by
  let r := id' (encIn := T)
  let t := r.snd'
  cases bit
  · exact (unary_poly.comp (r.fst'.fst'.prod (t.fst'.prod t.snd'.fst'))).of_enc_eq (fun _ => rfl)
  · exact (unary_poly.comp (r.fst'.fst'.prod (t.snd'.snd'.fst'.prod t.snd'.snd'.snd'))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] conditioned Pins.maskPrices leastPrice

theorem price_from_plan_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Term × Pins.Plan => priceFromPlan cap p.1 p.2) (encPair Ts PlanCode) N := by
  let rows := fst Ts PlanCode
  let plan := snd Ts PlanCode
  let changed := Pins.conditioned_rows_poly.comp (rows.prod plan.snd')
  exact least_price_poly.comp ((Pins.mask_prices_poly cap).comp (changed.prod plan.fst'))

attribute [local irreducible] onEndpoint unary priceFromPlan findJob

theorem output_poly (cap : Nat) : ComputableInPolyTime (output cap) J Ts := by
  let j := id' (encIn := J)
  let link := j.fst'
  let inside := j.snd'.fst'.fst'
  let outside := j.snd'.fst'.snd'
  let plan := j.snd'.snd'
  have price (bit : Bool) : ComputableInPolyTime (fun j : Job =>
      priceFromPlan cap (onEndpoint j.1 bit :: j.2.1.1) j.2.2) J N :=
    ((price_from_plan_poly cap).comp ((cons' ((on_endpoint_poly bit).comp link) inside).prod plan)).of_enc_eq
      (fun _ => rfl)
  exact (cons' (unary_poly.comp (link.fst'.snd'.prod ((price false).prod (price true)))) outside).of_enc_eq
    (fun _ => rfl)

theorem step_poly (cap : Nat) : ComputableInPolyTime (step cap) Ts Ts :=
  optionElimWithInput (body := fun (_ : List Term) j => output cap j) (find_job_poly cap) id'
    ((output_poly cap).comp (snd Ts J))

private theorem max_term_poly : ComputableInPolyTime termMax T N := by
  let t := snd E P
  exact binary_max' (binary_max' t.fst' t.snd'.fst') (binary_max' t.snd'.snd'.fst' t.snd'.snd'.snd')

theorem total_weight_poly : ComputableInPolyTime totalWeight Ts N := binary_sum.comp (map max_term_poly)

theorem name_bound_poly : ComputableInPolyTime nameBound Ts N := by
  let e := fst E P
  exact binary_sum.comp (map (binary_add' e.fst' e.snd'))

def stateSize (rows : List Term) : Nat :=
  rows.length * (12 * (N (nameBound rows)).length + 14 * (N (totalWeight rows)).length + 13)

theorem encoding_bound {current rows : List Term} (len : current.length ≤ rows.length)
    (weight : totalWeight current ≤ totalWeight rows) (labels : NamesBounded current (nameBound rows)) :
    (Ts current).length ≤ stateSize rows := by
  have small (r : Term) (hr : r ∈ current) :
      (T r).length ≤ 6 * (N (nameBound rows)).length + 7 * (N (totalWeight rows)).length + 6 := by
    have left := length_encNat_mono (labels r hr).1
    have right := length_encNat_mono (labels r hr).2
    have envelope := (term_max_le hr).trans weight
    have a := length_encNat_mono ((le_max_left r.2.empty r.2.left).trans ((le_max_left _ _).trans envelope))
    have b := length_encNat_mono ((le_max_right r.2.empty r.2.left).trans ((le_max_left _ _).trans envelope))
    have c := length_encNat_mono ((le_max_left r.2.right r.2.both).trans ((le_max_right _ _).trans envelope))
    have d := length_encNat_mono ((le_max_right r.2.right r.2.both).trans ((le_max_right _ _).trans envelope))
    change termMax r ≤ totalWeight rows at envelope
    simp only [T,E,P,N,length_encPair] at ⊢
    change (encNat r.2.1).length ≤ _ at a
    change (encNat r.2.2.1).length ≤ _ at b
    change (encNat r.2.2.2.1).length ≤ _ at c
    change (encNat r.2.2.2.2).length ≤ _ at d
    omega
  have bound := (length_encList_le T current small).trans (Nat.mul_le_mul_right _ len)
  convert bound using 1
  unfold stateSize
  congr 1
  omega

theorem iterate_encoding_bound (cap : Nat) (rows : List Term) (i : Nat) :
    (Ts ((step cap)^[i] rows)).length ≤ stateSize rows := by
  obtain ⟨len,weight,labels⟩ := iterate_bounds cap rows i
  exact encoding_bound len weight labels

theorem state_size_poly_bound : PolyBounded (fun rows : List Term => (Ts rows).length) stateSize := by
  let fuel := length_list T
  have num : PolyBounded (fun rows : List Term => (Ts rows).length) (fun rows => rows.length) := by
    simpa only [encUnary_apply,List.length_replicate] using fuel.polyBounded_length
  unfold stateSize
  exact num.mul ((((PolyBounded.const 12).mul name_bound_poly.polyBounded_length).add
    ((PolyBounded.const 14).mul total_weight_poly.polyBounded_length)).add (.const 13))

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) Ts Ts :=
  ComputableInPolyTime.iterate (length_list T) id' (step_poly cap) state_size_poly_bound
    (fun rs i _ => iterate_encoding_bound cap rs i)

theorem preprocess_poly (cap : Nat) : ComputableInPolyTime (preprocess cap) Ts Ts :=
  (run_poly cap).comp (Factor.split_neutral_poly.comp merge_poly)

attribute [local irreducible] ComputableInPolyTime encList encPair Factor.solve preprocess in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) Q OB := by
  have query : ComputableInPolyTime (fun q : Query => (preprocess cap q.1,q.2)) Q Q :=
    (((preprocess_poly cap).comp (fst Ts N)).prod (snd Ts N)).of_enc_eq (fun _ => rfl)
  exact ((Factor.solve_poly cap).comp query).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encList encPair Factor.solve attempt in
theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q OB :=
  (BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Factor.solve_poly cap)).of_enc_eq (fun _ => rfl)

private abbrev G := encPair Es N

def solveCover (cap : Nat) (q : DoubleCover.Tie.FixedPoint.Query) : Option Bool :=
  (attempt cap (Pins.coverRows q.1,q.2)).orElse fun _ => Factor.solveCover cap q

theorem solve_cover_exact {cap : Nat} {q : DoubleCover.Tie.FixedPoint.Query} {b : Bool}
    (found : solveCover cap q = some b) : b = true ↔ DoubleCover.Tie.FixedPoint.within q := by
  cases h : attempt cap (Pins.coverRows q.1,q.2) with
  | none => exact Factor.solve_cover_exact (by simpa [solveCover,h] using found)
  | some c =>
    have same : c = b := by simpa [solveCover,h] using found
    subst b
    exact (attempt_exact h).trans (Pins.cover_rows_exact q.1 q.2)

theorem solve_cover_preserves {cap : Nat} {q : DoubleCover.Tie.FixedPoint.Query} {b : Bool}
    (old : Factor.solveCover cap q = some b) : solveCover cap q = some b := by
  cases h : attempt cap (Pins.coverRows q.1,q.2) with
  | none => simp [solveCover,h,old]
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      (((attempt_exact h).trans (Pins.cover_rows_exact q.1 q.2)).trans (Factor.solve_cover_exact old).symm)
    simp [solveCover,h,same]

attribute [local irreducible] ComputableInPolyTime encList encPair attempt Pins.coverRows Factor.solveCover in
theorem solve_cover_poly (cap : Nat) : ComputableInPolyTime (solveCover cap) G OB := by
  have query : ComputableInPolyTime (fun q : DoubleCover.Tie.FixedPoint.Query => (Pins.coverRows q.1,q.2)) G Q :=
    ((Pins.cover_rows_poly.comp (fst Es N)).prod (snd Es N)).of_enc_eq (fun _ => rfl)
  have first : ComputableInPolyTime (fun q : DoubleCover.Tie.FixedPoint.Query => attempt cap (Pins.coverRows q.1,q.2))
      G OB := ((attempt_poly cap).comp query).of_enc_eq (fun _ => rfl)
  exact (BinaryTorsoPath.Mixed.orElse_poly first (Factor.solve_cover_poly cap)).of_enc_eq (fun _ => rfl)

def atSource (cap : Nat) (v : VertexCoverInstance) : Option Bool :=
  if v.k ≤ v.graph.vertices.toFinset.card then
    solveCover cap (DoubleCover.Tie.FixedPoint.clean v.graph,v.k)
  else some false

theorem at_source_exact {cap : Nat} {v : VertexCoverInstance} {b : Bool}
    (answer : atSource cap v = some b) : b = true ↔ v ∈ VertexCover := by
  rw [DoubleCover.Tie.FixedPoint.source_exact]
  by_cases fit : v.k ≤ v.graph.vertices.toFinset.card
  · have yes : solveCover cap (DoubleCover.Tie.FixedPoint.clean v.graph,v.k) = some b := by
      simpa only [atSource,ite_eq_left fit] using answer
    exact (solve_cover_exact yes).trans (and_iff_right fit).symm
  · have no : false = b := by
      simpa only [atSource,ite_eq_right fit,Option.some.injEq] using answer
    subst b
    exact iff_of_false (by decide) (fun yes => fit yes.1)

theorem at_source_poly (cap : Nat) :
    ComputableInPolyTime (atSource cap) encVertexCoverInstance OB := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have budget : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have label : ComputableInPolyTime Graph.vertices encGraph Ns := by fun_prop
  let count := unary_to_binary.comp ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp (label.comp graph)))
  let request := (DoubleCover.Tie.FixedPoint.clean_poly.comp graph).prod budget
  let run := (binary_le' budget count).ite ((solve_cover_poly cap).comp request) (const (some false))
  apply run.of_enc_eq
  intro q
  have same : q.graph.vertices.dedup.length = q.graph.vertices.toFinset.card := by
    rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simp only [atSource,Function.comp_apply,same,decide_eq_true_eq]

def fromSAT (cap : Nat) (f : CNF Nat) : Option Bool :=
  atSource cap (IndependentSet.toVertexCover (SAT.toIndependentSet f))

theorem from_sat_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSAT cap f = some b) :
    b = true ↔ f.Satisfiable :=
  (at_source_exact answer).trans ((IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _))

theorem from_sat_poly (cap : Nat) : ComputableInPolyTime (fromSAT cap) encCNF OB :=
  (at_source_poly cap).comp (IndependentSet.computableInPolyTime_toVertexCover.comp SAT.computableInPolyTime_toIndependentSet)

theorem from_sat_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Factor.fromSAT cap f = some b) : fromSAT cap f = some b := by
  unfold Factor.fromSAT fromSAT at *
  let v := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  change Factor.atSource cap v = some b at old
  change atSource cap v = some b
  by_cases fit : v.k ≤ v.graph.vertices.toFinset.card
  · simp only [atSource,ite_eq_left fit]
    exact solve_cover_preserves (by simpa only [Factor.atSource,ite_eq_left fit] using old)
  · simpa only [Factor.atSource,atSource,ite_eq_right fit] using old

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Bridge
