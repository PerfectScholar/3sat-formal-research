import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentMoment

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def thickMomentTableCheck (rs : Ramps) (radius : Nat) (keys : List Int) (rows : GridRows) : Option Bool :=
  let data := thickMomentData rs radius keys rows
  if thickDataReady data then
    (thickGridPrepare rs radius keys rows).bind fun tab=>
      mergeDecisions ((thickComponentStates tab).map (thickComponentMoment rs radius rows data))
  else none

def thickMomentCheck (rs : Ramps) (cap radius : Nat) (rows : GridRows) : Option Bool :=
  (cappedScoreRun cap (gridFiberVectors rows)).bind fun table=>
    thickMomentTableCheck rs radius (table.map Prod.fst) rows

theorem thick_moment_table_exact {rs : Ramps} {radius : Nat} {keys : List Int} {rows : GridRows} {o : Bool}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (hit : thickMomentTableCheck rs radius keys rows=some o) :
    o=true↔SampleFits rs (perturbedRows rows) := by
  let data := thickMomentData rs radius keys rows
  let vs := gridFiberVectors rows
  by_cases ready : thickDataReady data=true
  · have good : thickGeometryReady rs radius keys rows=true := ready
    cases prep : thickGridPrepare rs radius keys rows with
    | none => simp [thickMomentTableCheck,data,ready,prep] at hit
    | some tab =>
      have eq : tab=unitFiberRunRadius keys radius vs := bounded_unit_radius_sound prep
      let states := thickComponentStates tab
      let checker := thickComponentMoment rs radius rows data
      have merged : mergeDecisions (states.map checker)=some o := by
        simpa [thickMomentTableCheck,data,ready,prep,states,checker] using hit
      constructor
      · intro yes s valid
        have nd : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [(perturb_labels rows).1]
        obtain ⟨t,tm,same⟩ := labeled_spins_realize (gridCoarse rows) nd s valid
        have tv := labeled_spins_valid _ tm
        let q := fieldRows (gridCoarse rows) t
        let z := fieldRows (gridFine rows) t
        have actual : pointScore vs q z := grid_fiber_actual rows t tv
        obtain ⟨p,pm,_,_,h⟩ := thick_point_component_exact (radius:=radius) cover actual
        let k : ThickComponentId := (q,p)
        have km : k∈states := by
          change k∈thickComponentStates tab
          rw [eq]
          exact thick_component_states_mem pm
        have chosen : t∈thickSelectedSpins keys radius rows [] k := by
          apply List.mem_filter.mpr
          refine ⟨tm,?_⟩
          unfold thickSpinKey
          rw [empty_local_conditions,ite_eq_left rfl]
          exact beq_iff_eq.mpr h
        rw [yes] at merged
        have pass := merged_decisions_true merged _ (List.mem_map_of_mem km)
        have fit := (thick_component_moment_exact unique cover good pass).mp rfl t chosen
        have agrees (d : Nat×Int) (hd : d∈perturbedRows rows) : t d.1=s d.1 := by
          obtain ⟨e,em,rfl⟩ := List.mem_map.mp hd
          exact same (e.1,e.2.1) (List.mem_map_of_mem em)
        rw [sampled_patch_agrees rs _ agrees,field_agrees _ agrees] at fit
        exact fit
      · intro fit
        cases o with
        | true => rfl
        | false =>
          obtain ⟨k,_,negative⟩ := List.mem_map.mp (merged_decisions_false merged)
          have localFit : ∀ s∈thickSelectedSpins keys radius rows [] k,
              energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
            intro s mem
            exact fit s (labeled_spins_valid _ (List.mem_filter.mp mem).1)
          have bad := (thick_component_moment_exact unique cover good negative).mpr localFit
          contradiction
  · simp [thickMomentTableCheck,data,ready] at hit

theorem thick_moment_check_exact {rs : Ramps} {cap radius : Nat} {rows : GridRows} {o : Bool}
    (unique : (rows.map Prod.fst).Nodup) (hit : thickMomentCheck rs cap radius rows=some o) :
    o=true↔SampleFits rs (perturbedRows rows) := by
  cases prep : cappedScoreRun cap (gridFiberVectors rows) with
  | none => simp [thickMomentCheck,prep] at hit
  | some table =>
    have result : thickMomentTableCheck rs radius (table.map Prod.fst) rows=some o := by
      simpa [thickMomentCheck,prep] using hit
    exact thick_moment_table_exact unique (capped_score_keys_cover prep) result

def thickComponentReady (rs : Ramps) (radius : Nat) (k : ThickComponentId) : Bool :=
  profileHullUnbroken rs (k.1+k.2.1+(radius:Int)) (k.1+k.2.2-1-(radius:Int))

theorem thick_moment_table_complete {rs : Ramps} {radius : Nat} {keys : List Int} {rows : GridRows}
    {tab : UnitFiberTable} (ready : thickGeometryReady rs radius keys rows=true)
    (prep : thickGridPrepare rs radius keys rows=some tab)
    (passed : (thickComponentStates tab).all (thickComponentReady rs radius)=true) :
    ∃ o,thickMomentTableCheck rs radius keys rows=some o := by
  let data := thickMomentData rs radius keys rows
  let states := thickComponentStates tab
  let check := thickComponentMoment rs radius rows data
  let decisions := states.map check
  have total : ∀ x∈decisions,∃ b,x=some b := by
    intro x mem
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp mem
    let range : ScoreRange := (k.2.1+(radius:Int),k.2.2-1-(radius:Int))
    have h := List.all_eq_true.mp passed k km
    have eq : profileHullUnbroken rs (k.1+range.1) (k.1+range.2)=true := by
      unfold thickComponentReady at h
      change profileHullUnbroken rs (k.1+(k.2.1+(radius:Int))) (k.1+(k.2.2-1-(radius:Int)))=true
      rw [show k.1+(k.2.1+(radius:Int))=k.1+k.2.1+(radius:Int) by ring,
        show k.1+(k.2.2-1-(radius:Int))=k.1+k.2.2-1-(radius:Int) by ring]
      exact h
    exact ⟨thickConditionalZero data k (fineErrorPolynomial rs rows k.1 range),
      by simp [check,thickComponentMoment,range,eq]⟩
  have dataReady : thickDataReady data=true := ready
  by_cases no : decisions.any (fun x=>x==some false)=true
  · exact ⟨false,by simp [thickMomentTableCheck,data,dataReady,prep,mergeDecisions,decisions,check,states,no]⟩
  · have yes : decisions.all (fun x=>x==some true)=true := by
      apply List.all_eq_true.mpr
      intro x mem
      obtain ⟨b,rfl⟩ := total x mem
      cases b with
      | true => rfl
      | false => exact False.elim (no (List.any_eq_true.mpr ⟨some false,mem,by decide⟩))
    exact ⟨true,by simp [thickMomentTableCheck,data,dataReady,prep,mergeDecisions,decisions,check,states,no,yes]⟩

#print axioms thick_moment_check_exact
#print axioms thick_moment_table_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

