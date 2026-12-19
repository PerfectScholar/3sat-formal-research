import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCountDP

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev ThickPreparedLayer := GridRow×Option (UnitFiberTable×List ThickComponentId)
abbrev ThickCountContext := (SpinConditions×Nat)×ThickCountTable

def thickGridPrepare (rs : Ramps) (radius : Nat) (keys : List Int) (rows : GridRows) : Option UnitFiberTable :=
  let vs := gridFiberVectors rows
  boundedUnitFiberRunRadius ((((thickFiberCap rs,keys),jointRadius vs+radius+1),radius),vs)

def thickPrepareLayer (rs : Ramps) (radius : Nat) (keys : List Int) (d : GridRow) (tail : GridRows) :
    ThickPreparedLayer :=
  (d,(thickGridPrepare rs radius keys (d::tail)).map fun tab=>(tab,thickComponentStates tab))

def thickPrepareLayers (rs : Ramps) (radius : Nat) (keys : List Int) : GridRows→List ThickPreparedLayer
  | []=>[]
  | d::rows=>thickPrepareLayer rs radius keys d rows::thickPrepareLayers rs radius keys rows

def thickCountStepFor (cs : SpinConditions) (d : GridRow) (tab : UnitFiberTable) (prev : ThickCountTable)
    (states : List ThickComponentId) : ThickCountTable :=
  states.map fun k=>(k,thickBranchCount cs d tab 0 prev k+
    thickBranchCount cs d tab 1 prev k+thickBranchCount cs d tab (-1) prev k)

def boundedThickCountStep (ctx : ThickCountContext) (prev : Option ThickCountTable) (stage : ThickPreparedLayer) :
    Option ThickCountTable :=
  prev.bind fun old=>stage.2.bind fun layer=>
    let out := thickCountStepFor ctx.1.1 stage.1 layer.1 old layer.2
    if out.all (fun row=>decide (row.2≤ctx.1.2)) then some out else none

def boundedThickCountFold (p : ThickCountContext×List ThickPreparedLayer) : Option ThickCountTable :=
  p.2.foldr (fun stage st=>boundedThickCountStep p.1 st stage) (some p.1.2)

def computedThickCountTable (rs : Ramps) (radius : Nat) (keys : List Int)
    (rows : GridRows) (cs : SpinConditions) : Option ThickCountTable :=
  boundedThickCountFold (((cs,3^rows.length),thickCountStart (unitFiberRunRadius keys radius []) radius),
    thickPrepareLayers rs radius keys rows)

def thickGeometryReady (rs : Ramps) (radius : Nat) (keys : List Int) (rows : GridRows) : Bool :=
  (thickPrepareLayers rs radius keys rows).all (fun stage=>stage.2.isSome)

theorem thick_prepared_fold_sound {rs : Ramps} {radius : Nat} {keys : List Int}
    {rows : GridRows} {cs : SpinConditions} {limit : Nat} {out : ThickCountTable}
    (hit : boundedThickCountFold (((cs,limit),thickCountStart (unitFiberRunRadius keys radius []) radius),
      thickPrepareLayers rs radius keys rows)=some out) :
    out=thickCountRun keys radius cs rows := by
  induction rows generalizing out with
  | nil => exact (Option.some.inj hit).symm
  | cons d rows ih =>
    let ctx : ThickCountContext := ((cs,limit),thickCountStart (unitFiberRunRadius keys radius []) radius)
    change boundedThickCountStep ctx (boundedThickCountFold (ctx,thickPrepareLayers rs radius keys rows))
      (thickPrepareLayer rs radius keys d rows)=some out at hit
    cases prev : boundedThickCountFold (ctx,thickPrepareLayers rs radius keys rows) with
    | none => simp [boundedThickCountStep,prev] at hit
    | some old =>
      have oldEq := ih prev
      cases stage : thickGridPrepare rs radius keys (d::rows) with
      | none => simp [boundedThickCountStep,thickPrepareLayer,prev,stage] at hit
      | some tab =>
        have eq : tab=unitFiberRunRadius keys radius (gridFiberVectors (d::rows)) :=
          bounded_unit_radius_sound stage
        subst tab
        let next := thickCountStepFor cs d (unitFiberRunRadius keys radius (gridFiberVectors (d::rows))) old
              (thickComponentStates (unitFiberRunRadius keys radius (gridFiberVectors (d::rows))))
        have branch : (if next.all (fun row=>decide (row.2≤limit)) then some next else none)=some out := by
          simpa only [boundedThickCountStep,thickPrepareLayer,prev,stage,Option.bind_some,Option.map_some,
            ctx,Prod.fst,Prod.snd,next] using hit
        have h : next=out := by
          split at branch
          · exact Option.some.inj branch
          · contradiction
        rw [← h]
        dsimp only [next]
        rw [oldEq]
        rfl

theorem thick_prepared_fold_complete {rs : Ramps} {r : Ramp} (hr : r∈rs) (mass : 0<r.2)
    {keys : List Int} {rows : GridRows} {cs : SpinConditions} {limit : Nat}
    (bound : 3^rows.length≤limit) (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (fit : SampleFits rs (perturbedRows rows)) :
    boundedThickCountFold (((cs,limit),thickCountStart (unitFiberRunRadius keys r.1 []) r.1),
      thickPrepareLayers rs r.1 keys rows)=some (thickCountRun keys r.1 cs rows) := by
  induction rows with
  | nil => rfl
  | cons d rows ih =>
    have nd := List.nodup_cons.mp unique
    have sub : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem d.2.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    have original : ((perturbedRows (d::rows)).map Prod.fst).Nodup := by rwa [(perturb_labels (d::rows)).2.2]
    have tailFit : SampleFits rs (perturbedRows rows) := by
      change (([perturbRow d]++perturbedRows rows).map Prod.fst).Nodup at original
      exact sample_fit_append_right original fit
    have subBound : 3^rows.length≤limit := by
      change 3^(rows.length+1)≤limit at bound
      rw [pow_succ] at bound
      omega
    have previous := ih subBound nd.2 sub tailFit
    let ctx : ThickCountContext := ((cs,limit),thickCountStart (unitFiberRunRadius keys r.1 []) r.1)
    let tab := unitFiberRunRadius keys r.1 (gridFiberVectors (d::rows))
    have stage : thickGridPrepare rs r.1 keys (d::rows)=some tab :=
      bounded_thick_grid_complete hr mass fit unique keys cover
    have all : (thickCountRun keys r.1 cs (d::rows)).all (fun row=>decide (row.2≤limit))=true := by
      apply List.all_eq_true.mpr
      intro row mem
      exact decide_eq_true_eq.mpr ((thick_count_run_row_bound unique cover cs mem).trans bound)
    change boundedThickCountStep ctx (boundedThickCountFold (ctx,thickPrepareLayers rs r.1 keys rows))
      (thickPrepareLayer rs r.1 keys d rows)=_
    rw [previous]
    simp only [boundedThickCountStep,thickPrepareLayer,stage,Option.map_some,Option.bind_some,ctx]
    change (if (thickCountRun keys r.1 cs (d::rows)).all (fun row=>decide (row.2≤limit)) then
      some (thickCountRun keys r.1 cs (d::rows)) else none)=_ 
    rw [ite_eq_left all]

theorem computed_thick_count_exact {rs : Ramps} {radius : Nat} {keys : List Int} {rows : GridRows}
    {cs : SpinConditions} {out : ThickCountTable}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (hit : computedThickCountTable rs radius keys rows cs=some out) (k : ThickComponentId) :
    thickCountLookup out k=(thickSpinKeys keys radius rows cs).count (some k) := by
  rw [thick_prepared_fold_sound hit,thick_count_run_exact unique cover cs]

theorem computed_thick_count_complete {rs : Ramps} {r : Ramp} (hr : r∈rs) (mass : 0<r.2)
    {keys : List Int} {rows : GridRows} {cs : SpinConditions}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (fit : SampleFits rs (perturbedRows rows)) :
    computedThickCountTable rs r.1 keys rows cs=some (thickCountRun keys r.1 cs rows) :=
  thick_prepared_fold_complete hr mass le_rfl unique cover fit

theorem thick_geometry_ready_of_fit {rs : Ramps} {r : Ramp} (hr : r∈rs) (mass : 0<r.2)
    {keys : List Int} {rows : GridRows} (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (fit : SampleFits rs (perturbedRows rows)) : thickGeometryReady rs r.1 keys rows=true := by
  induction rows with
  | nil => rfl
  | cons d rows ih =>
    have nd := List.nodup_cons.mp unique
    have sub : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem d.2.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    have original : ((perturbedRows (d::rows)).map Prod.fst).Nodup := by rwa [(perturb_labels (d::rows)).2.2]
    have tailFit : SampleFits rs (perturbedRows rows) := by
      change (([perturbRow d]++perturbedRows rows).map Prod.fst).Nodup at original
      exact sample_fit_append_right original fit
    have stage : thickGridPrepare rs r.1 keys (d::rows)=some (unitFiberRunRadius keys r.1 (gridFiberVectors (d::rows))) :=
      bounded_thick_grid_complete hr mass fit unique keys cover
    have tail := ih nd.2 sub tailFit
    simpa [thickGeometryReady,thickPrepareLayers,thickPrepareLayer,stage] using tail

theorem thick_prepared_fold_ready {rs : Ramps} {radius : Nat}
    {keys : List Int} {rows : GridRows} {cs : SpinConditions} {limit : Nat}
    (bound : 3^rows.length≤limit) (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (ready : thickGeometryReady rs radius keys rows=true) :
    boundedThickCountFold (((cs,limit),thickCountStart (unitFiberRunRadius keys radius []) radius),
      thickPrepareLayers rs radius keys rows)=some (thickCountRun keys radius cs rows) := by
  induction rows with
  | nil => rfl
  | cons d rows ih =>
    have nd := List.nodup_cons.mp unique
    have sub : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem d.2.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    have subBound : 3^rows.length≤limit := by
      change 3^(rows.length+1)≤limit at bound
      rw [pow_succ] at bound
      omega
    have h : (thickPrepareLayer rs radius keys d rows).2.isSome=true ∧ thickGeometryReady rs radius keys rows=true := by
      simpa only [thickGeometryReady,thickPrepareLayers,List.all_cons,Bool.and_eq_true] using ready
    let ctx : ThickCountContext := ((cs,limit),thickCountStart (unitFiberRunRadius keys radius []) radius)
    let tab := unitFiberRunRadius keys radius (gridFiberVectors (d::rows))
    have stage : thickGridPrepare rs radius keys (d::rows)=some tab := by
      cases prep : thickGridPrepare rs radius keys (d::rows) with
      | none => simp [thickPrepareLayer,prep] at h
      | some t =>
        have eq : t=tab := bounded_unit_radius_sound prep
        rw [eq]
    have previous := ih subBound nd.2 sub h.2
    have all : (thickCountRun keys radius cs (d::rows)).all (fun row=>decide (row.2≤limit))=true := by
      apply List.all_eq_true.mpr
      intro row mem
      exact decide_eq_true_eq.mpr ((thick_count_run_row_bound unique cover cs mem).trans bound)
    change boundedThickCountStep ctx (boundedThickCountFold (ctx,thickPrepareLayers rs radius keys rows))
      (thickPrepareLayer rs radius keys d rows)=_
    rw [previous]
    simp only [boundedThickCountStep,thickPrepareLayer,stage,Option.map_some,Option.bind_some,ctx]
    change (if (thickCountRun keys radius cs (d::rows)).all (fun row=>decide (row.2≤limit)) then
      some (thickCountRun keys radius cs (d::rows)) else none)=_
    rw [ite_eq_left all]

theorem computed_thick_count_ready {rs : Ramps} {radius : Nat}
    {keys : List Int} {rows : GridRows} {cs : SpinConditions} (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (ready : thickGeometryReady rs radius keys rows=true) :
    computedThickCountTable rs radius keys rows cs=some (thickCountRun keys radius cs rows) :=
  thick_prepared_fold_ready le_rfl unique cover ready

#print axioms thick_prepared_fold_sound
#print axioms computed_thick_count_exact
#print axioms computed_thick_count_complete
#print axioms thick_geometry_ready_of_fit
#print axioms computed_thick_count_ready

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

