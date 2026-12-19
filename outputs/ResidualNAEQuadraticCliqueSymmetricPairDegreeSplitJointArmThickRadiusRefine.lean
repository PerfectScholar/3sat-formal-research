import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

-- Increasing the radius merges components and contains their actual endpoint hulls.
theorem radius_fiber_refines {keys : List Int} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {small large : Nat} (le : small≤large)
    {q : Int} {p : FieldInterval} (mem : p∈radiusFiberList keys small vs q) :
    ∃ t∈radiusFiberList keys large vs q,
      t.1+(large:Int)≤p.1+(small:Int) ∧ p.2-1-(small:Int)≤t.2-1-(large:Int) := by
  let dest := radiusFiberList keys large vs q
  have ordered := (unit_fiber_radius_thick_valid keys large vs q).2
  have wide := (unit_fiber_radius_thick_valid keys small vs q).1 p mem
  have all : ∀ x,p.1≤x→x≤p.2-1→unitIntervalUnion dest x := by
    intro x low high
    obtain ⟨y,act,near⟩ := (unit_fiber_radius_exact keys small vs cover q x).mp
      ⟨p,mem,low,by omega⟩
    exact (unit_fiber_radius_exact keys large vs cover q x).mpr ⟨y,act,near.trans le⟩
  obtain ⟨t,tm,low,high⟩ := unit_interval_connected_contains ordered p.1 (p.2-1) (by omega) all
  obtain ⟨loActual,hiActual⟩ := radius_fiber_endpoints_actual keys small vs cover mem
  obtain ⟨a,am,alo,ahi⟩ := radius_fiber_contains_actual keys large vs cover loActual
  obtain ⟨b,bm,blo,bhi⟩ := radius_fiber_contains_actual keys large vs cover hiActual
  have e1 : a=t := unit_interval_unique (x:=p.1+(small:Int)) ordered am tm
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  have e2 : b=t := unit_interval_unique (x:=p.2-1-(small:Int)) ordered bm tm
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  exact ⟨t,tm,e1 ▸ alo,e2 ▸ bhi⟩

theorem radius_fiber_nodup (keys : List Int) (radius : Nat) (vs : List JointPoint) (q : Int) :
    (radiusFiberList keys radius vs q).Nodup := by
  have valid := unit_fiber_radius_thick_valid keys radius vs q
  apply valid.2.imp_of_mem
  intro p t hp _ h same
  subst t
  have width := (unit_fiber_radius_thick_valid keys radius vs q).1 p hp
  omega

theorem radius_fiber_count_mono {keys : List Int} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {small large : Nat} (le : small≤large) (q : Int) :
    (radiusFiberList keys large vs q).length≤(radiusFiberList keys small vs q).length := by
  classical
  let bigPs := radiusFiberList keys large vs q
  let smallPs := radiusFiberList keys small vs q
  have existsRep (t : FieldInterval) (mem : t∈bigPs) :
      ∃ p∈smallPs,p.1+(small:Int)≤t.1+(large:Int) ∧ t.1+(large:Int)≤p.2-1-(small:Int) :=
    radius_fiber_contains_actual keys small vs cover (radius_fiber_endpoints_actual keys large vs cover mem).1
  let f (t : FieldInterval) := if h : t∈bigPs then Classical.choose (existsRep t h) else (0,0)
  have spec (t : FieldInterval) (h : t∈bigPs) :
      f t∈smallPs ∧ (f t).1+(small:Int)≤t.1+(large:Int) ∧ t.1+(large:Int)≤(f t).2-1-(small:Int) := by
    unfold f
    rw [dite_eq_left h]
    exact Classical.choose_spec (existsRep t h)
  have inj : Set.InjOn f (bigPs.toFinset : Set FieldInterval) := by
    intro t ht u hu eq
    have ht' := List.mem_toFinset.mp ht
    have hu' := List.mem_toFinset.mp hu
    have a := spec t ht'
    have b := spec u hu'
    rw [← eq] at b
    obtain ⟨v,vm,lo,hi⟩ := radius_fiber_refines cover le a.1
    have ordered := (unit_fiber_radius_thick_valid keys large vs q).2
    have wt := radius_fiber_eroded_ordered keys large vs ht'
    have wu := radius_fiber_eroded_ordered keys large vs hu'
    have eqt : t=v := unit_interval_unique (x:=t.1+(large:Int)) ordered ht' vm
      ⟨by omega,by omega⟩ ⟨by have h:=a.2; omega,by have h:=a.2; omega⟩
    have equ : u=v := unit_interval_unique (x:=u.1+(large:Int)) ordered hu' vm
      ⟨by omega,by omega⟩ ⟨by have h:=b.2; omega,by have h:=b.2; omega⟩
    exact eqt.trans equ.symm
  have into : ∀ t∈bigPs.toFinset,f t∈smallPs.toFinset := fun t h=>
    List.mem_toFinset.mpr (spec t (List.mem_toFinset.mp h)).1
  have h := Finset.card_le_card_of_injOn f into inj
  simpa [bigPs,smallPs,List.toFinset_card_of_nodup (radius_fiber_nodup keys large vs q),
    List.toFinset_card_of_nodup (radius_fiber_nodup keys small vs q)] using h

theorem radius_prefix_width_mono {cap : Nat} {keys : List Int} {small large : Nat}
    {vs : List JointPoint} (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys)
    (le : small≤large) (bound : RadiusFiberPrefixBound cap keys small vs) :
    RadiusFiberPrefixBound cap keys large vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    refine ⟨?_,ih sub bound.2⟩
    intro row mem
    have keyMem : row.1∈keys := by
      rw [← unit_fiber_radius_keys keys large (v::vs)]
      exact List.mem_map_of_mem mem
    obtain ⟨old,oldMem,eq⟩ := List.mem_map.mp (show row.1∈(unitFiberRunRadius keys small (v::vs)).map Prod.fst by
      rwa [unit_fiber_radius_keys])
    have width := radius_fiber_count_mono cover le row.1
    unfold radiusFiberList at width
    rw [unit_fiber_radius_row_lookup keys large (v::vs) mem,← eq,
      unit_fiber_radius_row_lookup keys small (v::vs) oldMem] at width
    exact width.trans (bound.1 old oldMem)

theorem bounded_unit_radius_width_of_hit {ctx : UnitFiberBudget} {radius : Nat} {vs : List JointPoint} {tab : UnitFiberTable}
    (hit : boundedUnitFiberRunRadius ((ctx,radius),vs)=some tab) :
    RadiusFiberPrefixBound ctx.1.1 ctx.1.2 radius vs := by
  induction vs generalizing tab with
  | nil => trivial
  | cons v vs ih =>
    change boundedUnitFiberStep ctx (boundedUnitFiberRunRadius ((ctx,radius),vs)) v=some tab at hit
    cases prev : boundedUnitFiberRunRadius ((ctx,radius),vs) with
    | none => simp [boundedUnitFiberStep,prev] at hit
    | some old =>
      have eq := bounded_unit_radius_sound prev
      subst old
      refine ⟨?_,ih prev⟩
      let out := unitFiberUpdate ctx.1.2 v (unitFiberRunRadius ctx.1.2 radius vs)
      by_cases guard : out.all (unitFiberGuard ctx.1.1 ctx.2)=true
      · intro row mem
        have check := List.all_eq_true.mp guard row mem
        simp only [unitFiberGuard,Bool.and_eq_true,decide_eq_true_eq] at check
        exact check.1
      · simp [boundedUnitFiberStep,prev,out,guard] at hit

theorem thick_geometry_ready_iff_width {rs : Ramps} {keys : List Int} {rows : GridRows} {radius : Nat}
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys) :
    thickGeometryReady rs radius keys rows=true↔
      RadiusFiberPrefixBound (thickFiberCap rs) keys radius (gridFiberVectors rows) := by
  induction rows with
  | nil => simp [thickGeometryReady,thickPrepareLayers,RadiusFiberPrefixBound,gridFiberVectors]
  | cons d rows ih =>
    have sub : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem d.2.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    constructor
    · intro ready
      have h : (thickPrepareLayer rs radius keys d rows).2.isSome=true := by
        have all : (thickPrepareLayer rs radius keys d rows).2.isSome=true ∧
            thickGeometryReady rs radius keys rows=true := by
          simpa only [thickGeometryReady,thickPrepareLayers,List.all_cons,Bool.and_eq_true] using ready
        exact all.1
      cases prep : thickGridPrepare rs radius keys (d::rows) with
      | none => simp [thickPrepareLayer,prep] at h
      | some tab => exact bounded_unit_radius_width_of_hit prep
    · intro width
      have prep : thickGridPrepare rs radius keys (d::rows)=some (unitFiberRunRadius keys radius (gridFiberVectors (d::rows))) :=
        bounded_unit_radius_complete cover le_rfl width
      have tail := (ih sub).mpr width.2
      simpa [thickGeometryReady,thickPrepareLayers,thickPrepareLayer,prep] using tail

theorem thick_geometry_ready_mono {rs : Ramps} {keys : List Int} {rows : GridRows} {small large : Nat}
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (le : small≤large) (ready : thickGeometryReady rs small keys rows=true) :
    thickGeometryReady rs large keys rows=true :=
  (thick_geometry_ready_iff_width cover).mpr
    (radius_prefix_width_mono cover le ((thick_geometry_ready_iff_width cover).mp ready))

theorem profile_hull_unbroken_sub {rs : Ramps} {a b c d : Int} (lo : a≤c) (hi : d≤b)
    (pass : profileHullUnbroken rs a b=true) : profileHullUnbroken rs c d=true := by
  apply List.all_eq_true.mpr
  intro r mem
  have h := of_decide_eq_true (List.all_eq_true.mp pass r mem)
  apply decide_eq_true_eq.mpr
  omega

theorem thick_affine_radius_refines {rs : Ramps} {keys : List Int} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {small large : Nat} (le : small≤large)
    {q : Int} (pass : ∀ t∈radiusFiberList keys large vs q,thickComponentReady rs large (q,t)=true)
    {p : FieldInterval} (mem : p∈radiusFiberList keys small vs q) :
    thickComponentReady rs small (q,p)=true := by
  obtain ⟨t,tm,lo,hi⟩ := radius_fiber_refines cover le mem
  have h := pass t tm
  change profileHullUnbroken rs (q+t.1+(large:Int)) (q+t.2-1-(large:Int))=true at h
  change profileHullUnbroken rs (q+p.1+(small:Int)) (q+p.2-1-(small:Int))=true
  exact profile_hull_unbroken_sub (by omega) (by omega) h

#print axioms radius_fiber_refines
#print axioms radius_fiber_count_mono
#print axioms thick_geometry_ready_iff_width
#print axioms thick_geometry_ready_mono
#print axioms thick_affine_radius_refines

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

