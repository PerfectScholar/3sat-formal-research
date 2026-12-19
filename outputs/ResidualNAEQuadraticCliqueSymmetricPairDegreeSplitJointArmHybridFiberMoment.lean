import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSparseFiberMoment

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def hybridMomentRow (rs : Ramps) (keys carrier : List Int) (rows : GridRows)
    (samples : FiberSampleTable) (row : Int×Option ScoreRange) : Option Bool :=
  match fineMomentRowCheck rs keys rows row with
  | some o=>some o
  | none=>sparseMomentRow rs carrier rows row.1 (fiberSampleLookup samples row.1)

def hybridMomentTable (rs : Ramps) (sampleCap : Nat) (rows : GridRows) (table : ScoreRangeTable) :
    Option Bool :=
  let vs := gridFiberVectors rows
  let keys := table.map Prod.fst
  let carrier := sparseCarrierKeys sampleCap keys (sparseRadix (jointRadius vs)) vs
  let samples := fiberSampleRun sampleCap keys vs
  mergeDecisions (table.map (hybridMomentRow rs keys carrier rows samples))

def hybridMomentCheck (rs : Ramps) (cap sampleCap : Nat) (rows : GridRows) : Option Bool :=
  (cappedScoreRun cap (gridFiberVectors rows)).bind (hybridMomentTable rs sampleCap rows)

theorem hybrid_moment_row_exact {rs : Ramps} {cap : Nat} {keys carrier : List Int}
    {rows : GridRows} {q : Int} {range : Option ScoreRange} {o : Bool}
    (unique : ((gridCoarse rows).map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (includes : ∀ a∈sparseCarrierKeys cap keys (sparseRadix (jointRadius (gridFiberVectors rows))) (gridFiberVectors rows),a∈carrier)
    (bounds : RangeExact (pointScore (gridFiberVectors rows) q) range)
    (hit : hybridMomentRow rs keys carrier rows (fiberSampleRun cap keys (gridFiberVectors rows)) (q,range)=some o) :
    o=true↔∀ s∈selectedFiberSpins (gridCoarse rows) [] q,
      energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
  cases first : fineMomentRowCheck rs keys rows (q,range) with
  | none =>
    have h : sparseMomentRow rs carrier rows q
        (fiberSampleLookup (fiberSampleRun cap keys (gridFiberVectors rows)) q)=some o := by
      simpa [hybridMomentRow,first] using hit
    exact sparse_moment_row_exact unique cover includes rfl h
  | some b =>
    have eq : b=o := by simpa [hybridMomentRow,first] using hit
    subst o
    have c : ∀ k∈fieldValues ((gridCoarse rows).map Prod.snd),k∈keys := by
      rw [← grid_fiber_keys]
      exact cover
    exact fine_moment_row_exact unique c bounds first

theorem hybrid_moment_check_exact {rs : Ramps} {cap sampleCap : Nat} {rows : GridRows} {o : Bool}
    (unique : (rows.map Prod.fst).Nodup) (hit : hybridMomentCheck rs cap sampleCap rows=some o) :
    o=true↔SampleFits rs (perturbedRows rows) := by
  let vs := gridFiberVectors rows
  have nd : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [(perturb_labels rows).1]
  cases ready : cappedScoreRun cap vs with
  | none => simp [hybridMomentCheck,vs,ready] at hit
  | some table =>
    let keys := table.map Prod.fst
    let carrier := sparseCarrierKeys sampleCap keys (sparseRadix (jointRadius vs)) vs
    let samples := fiberSampleRun sampleCap keys vs
    let checker := hybridMomentRow rs keys carrier rows samples
    have merge : mergeDecisions (table.map checker)=some o := by
      simpa [hybridMomentCheck,hybridMomentTable,vs,ready,keys,carrier,samples,checker] using hit
    have cover : ∀ k∈fieldValues ((gridCoarse rows).map Prod.snd),k∈keys := by
      rw [← grid_fiber_keys]
      exact capped_score_keys_cover ready
    have rowExact (row : Int×Option ScoreRange) (mem : row∈table) {b : Bool} (decided : checker row=some b) :
        b=true↔∀ s∈selectedFiberSpins (gridCoarse rows) [] row.1,
          energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
      have bounds := capped_score_run_exact cap vs ready row.1
      rw [capped_score_row_lookup cap vs ready mem] at bounds
      have c : ∀ k∈fieldValues (vs.map Prod.fst),k∈keys := by
        rw [grid_fiber_keys]
        exact cover
      exact hybrid_moment_row_exact nd c (fun _ h=>h) bounds decided
    constructor
    · intro yes s valid
      obtain ⟨t,tm,same⟩ := labeled_spins_realize (gridCoarse rows) nd s valid
      let q := fieldRows (gridCoarse rows) t
      obtain ⟨row,mem,key⟩ := capped_score_row_for_key cap vs ready q
        (by rw [grid_fiber_keys]; exact actual_field_values _ _ (labeled_spins_valid _ tm))
      rw [yes] at merge
      have pass := merged_decisions_true merge _ (List.mem_map_of_mem mem)
      have chosen : t∈selectedFiberSpins (gridCoarse rows) [] row.1 := by
        exact selected_fiber_spins_mem.mpr ⟨tm,key.symm,empty_local_conditions _ _⟩
      have fit := (rowExact row mem pass).mp rfl t chosen
      have agrees (d : Nat×Int) (hd : d∈perturbedRows rows) : t d.1=s d.1 := by
        obtain ⟨e,em,rfl⟩ := List.mem_map.mp hd
        exact same (e.1,e.2.1) (List.mem_map_of_mem em)
      rw [sampled_patch_agrees rs _ agrees,field_agrees _ agrees] at fit
      exact fit
    · intro fit
      cases o with
      | true => rfl
      | false =>
        obtain ⟨row,mem,negative⟩ := List.mem_map.mp (merged_decisions_false merge)
        have localFit : ∀ s∈selectedFiberSpins (gridCoarse rows) [] row.1,
            energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
          intro s mem
          exact fit s (labeled_spins_valid _ (selected_fiber_spins_mem.mp mem).1)
        have bad := (rowExact row mem negative).mpr localFit
        contradiction

def hybridRowReady (rs : Ramps) (samples : FiberSampleTable) (row : Int×Option ScoreRange) : Bool :=
  fineHullRowCheck rs row || (fiberSampleLookup samples row.1).isSome

theorem hybrid_moment_complete {rs : Ramps} {cap sampleCap : Nat} {rows : GridRows}
    {table : ScoreRangeTable} (ready : cappedScoreRun cap (gridFiberVectors rows)=some table)
    (passed : table.all (hybridRowReady rs (fiberSampleRun sampleCap (table.map Prod.fst) (gridFiberVectors rows)))=true) :
    ∃ o,hybridMomentCheck rs cap sampleCap rows=some o := by
  let vs := gridFiberVectors rows
  let keys := table.map Prod.fst
  let carrier := sparseCarrierKeys sampleCap keys (sparseRadix (jointRadius vs)) vs
  let samples := fiberSampleRun sampleCap keys vs
  let check := hybridMomentRow rs keys carrier rows samples
  let decisions := table.map check
  have total : ∀ x∈decisions,∃ b,x=some b := by
    intro x mem
    obtain ⟨row,hm,rfl⟩ := List.mem_map.mp mem
    have rh := List.all_eq_true.mp passed row hm
    cases h : fineMomentRowCheck rs keys rows row with
    | some o => exact ⟨o,by simp [check,hybridMomentRow,h]⟩
    | none =>
      have no : fineHullRowCheck rs row=false := by
        rcases row with ⟨q,r⟩
        cases r with
        | none => simp [fineMomentRowCheck] at h
        | some bounds =>
          by_cases pass : profileHullUnbroken rs (q+bounds.1) (q+bounds.2)=true
          · simp [fineMomentRowCheck,pass] at h
          · simp [fineHullRowCheck,pass]
      have yes : (fiberSampleLookup samples row.1).isSome=true := by
        simpa [hybridRowReady,no,samples] using rh
      cases e : fiberSampleLookup samples row.1 with
      | none => simp [e] at yes
      | some zs =>
        exact ⟨zs.all (sparseMomentPoint rs carrier rows row.1),by simp [check,hybridMomentRow,h,e,sparseMomentRow]⟩
  by_cases no : decisions.any (fun x=>x==some false)=true
  · exact ⟨false,by simp [hybridMomentCheck,hybridMomentTable,vs,ready,mergeDecisions,decisions,check,keys,carrier,samples,no]⟩
  · have yes : decisions.all (fun x=>x==some true)=true := by
      apply List.all_eq_true.mpr
      intro x mem
      obtain ⟨b,rfl⟩ := total x mem
      cases b with
      | true => rfl
      | false => exact False.elim (no (List.any_eq_true.mpr ⟨some false,mem,by decide⟩))
    exact ⟨true,by simp [hybridMomentCheck,hybridMomentTable,vs,ready,mergeDecisions,decisions,check,keys,carrier,samples,no,yes]⟩

theorem crossing_sparse_sample_controls :
    fineMomentCheck kinkPairRamps 1 [(0,0,20),(1,0,21)]=none ∧
    hybridMomentCheck kinkPairRamps 1 9 [(0,0,20),(1,0,21)]=some true := by
  let rows : GridRows := [(0,0,20),(1,0,21)]
  let table : ScoreRangeTable := [(0,some (-41,41))]
  have ready : cappedScoreRun 1 (gridFiberVectors rows)=some table := by decide
  have pass : table.all (hybridRowReady kinkPairRamps
      (fiberSampleRun 9 (table.map Prod.fst) (gridFiberVectors rows)))=true := by decide
  obtain ⟨b,h⟩ := hybrid_moment_complete ready pass
  have fit : SampleFits kinkPairRamps (perturbedRows rows) := kink_pair_exact
  have out := (hybrid_moment_check_exact (by decide) h).mpr fit
  exact ⟨by decide,by simpa [out] using h⟩

theorem sparse_carrier_dense_control :
    let rows : GridRows := [(0,1,1),(1,1,2),(2,1,4)]
    let keys : List Int := [-3,-2,-1,0,1,2,3]
    let vs := gridFiberVectors rows
    let samples := fiberSampleRun 2 keys vs
    let carrier := sparseCarrierKeys 2 keys (sparseRadix (jointRadius vs)) vs
    fiberSampleLookup samples 0=none ∧ fiberSampleLookup samples 3=some [7] ∧
      sparseMomentRow [] carrier rows 3 (fiberSampleLookup samples 3)=some true := by
  decide

#print axioms hybrid_moment_check_exact
#print axioms hybrid_moment_complete
#print axioms crossing_sparse_sample_controls
#print axioms sparse_carrier_dense_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

