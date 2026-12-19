import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberWidth
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem grid_fiber_realized (rows : GridRows) (unique : (rows.map Prod.fst).Nodup) {q z : Int}
    (reach : pointScore (gridFiberVectors rows) q z) :
    ∃ s : Nat→Int,Ternary s ∧ fieldRows (gridCoarse rows) s=q ∧ fieldRows (gridFine rows) s=z := by
  induction rows generalizing q z with
  | nil =>
    have h : q=0 ∧ z=0 := by simpa [gridFiberVectors,pointScore,jointPoints,Prod.mk.injEq] using reach
    exact ⟨fun _=>0,by intro _; simp,by simp [gridCoarse,gridFine,fieldRows,h]⟩
  | cons d rows ih =>
    have nd := List.nodup_cons.mp unique
    have awayC : d.1∉(gridCoarse rows).map Prod.fst := by rw [(perturb_labels rows).1]; exact nd.1
    have awayF : d.1∉(gridFine rows).map Prod.fst := by rw [(perturb_labels rows).2.1]; exact nd.1
    have extend (q₀ z₀ v : Int) (ok : SpinValue v)
        (prev : pointScore (gridFiberVectors rows) q₀ z₀) :
        ∃ s : Nat→Int,Ternary s ∧ fieldRows (gridCoarse (d::rows)) s=q₀+d.2.1*v ∧
          fieldRows (gridFine (d::rows)) s=z₀+d.2.2*v := by
      obtain ⟨s,valid,c,f⟩ := ih nd.2 prev
      refine ⟨updateSpin s d.1 v,update_ternary valid ok,?_⟩
      constructor
      · change d.2.1*updateSpin s d.1 v d.1+fieldRows (gridCoarse rows) (updateSpin s d.1 v)=_
        rw [field_agrees _ (zero_head_update (d:=(d.1,d.2.1)) awayC s v),c]
        simp [updateSpin,add_comm]
      · change d.2.2*updateSpin s d.1 v d.1+fieldRows (gridFine rows) (updateSpin s d.1 v)=_
        rw [field_agrees _ (zero_head_update (d:=(d.1,d.2.2)) awayF s v),f]
        simp [updateSpin,add_comm]
    rcases (point_score_cons d.2 (gridFiberVectors rows) q z).mp reach with h | h | h
    · simpa using extend q z 0 (by simp [SpinValue]) h
    · simpa using extend (q-d.2.1) (z-d.2.2) 1 (by simp [SpinValue]) h
    · simpa using extend (q+d.2.1) (z+d.2.2) (-1) (by simp [SpinValue]) h

theorem thick_grid_component_width {rs : Ramps} {rows : GridRows} {r : Ramp}
    (hr : r∈rs) (positive : 0<r.2) (fit : SampleFits rs (perturbedRows rows))
    (unique : (rows.map Prod.fst).Nodup)
    (keys : List Int) (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys) (q : Int) :
    (radiusFiberList keys r.1 (gridFiberVectors rows) q).length≤thickFiberCap rs := by
  let vs := gridFiberVectors rows
  let ps := radiusFiberList keys r.1 vs q
  let anchors := ps.map fun p=>q+p.1+(r.1:Int)
  have valid := unit_fiber_radius_thick_valid keys r.1 vs q
  have ordered : anchors.Pairwise (fun x y=>x+((2*r.1:Nat):Int)<y) := by
    apply List.pairwise_map.mpr
    apply valid.2.imp_of_mem
    intro p t hp _ gap
    have wide := valid.1 p hp
    push_cast at *
    omega
  have separated := ordered_anchor_gap (2*r.1) anchors ordered
  have reachable : ∀ x∈anchors,x∈fieldValues ((perturbedRows rows).map Prod.snd) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have actual := (radius_fiber_endpoints_actual keys r.1 vs cover hp).1
    obtain ⟨s,valid,c,f⟩ := grid_fiber_realized rows unique actual
    have eq : fieldRows (perturbedRows rows) s=q+p.1+(r.1:Int) := by
      rw [perturb_field_add,c,f]
      ring
    rw [← eq]
    exact actual_field_values _ s valid
  have nd : ((perturbedRows rows).map Prod.fst).Nodup := by rwa [(perturb_labels rows).2.2]
  have count := separated_field_width hr positive fit nd anchors separated.1 reachable separated.2
  simpa [anchors,ps,thickFiberCap] using count

theorem thick_grid_prefix_width {rs : Ramps} {rows : GridRows} {r : Ramp}
    (hr : r∈rs) (positive : 0<r.2) (fit : SampleFits rs (perturbedRows rows))
    (unique : (rows.map Prod.fst).Nodup)
    (keys : List Int) (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys) :
    RadiusFiberPrefixBound (thickFiberCap rs) keys r.1 (gridFiberVectors rows) := by
  induction rows with
  | nil => trivial
  | cons d rows ih =>
    have sub : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem d.2.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    have nd := List.nodup_cons.mp unique
    have original : ((perturbedRows (d::rows)).map Prod.fst).Nodup := by rwa [(perturb_labels (d::rows)).2.2]
    have tailFit : SampleFits rs (perturbedRows rows) := by
      change (([perturbRow d]++perturbedRows rows).map Prod.fst).Nodup at original
      exact sample_fit_append_right original fit
    refine ⟨?_,ih tailFit nd.2 sub⟩
    intro row mem
    have h := thick_grid_component_width hr positive fit unique keys cover row.1
    unfold radiusFiberList at h
    rwa [unit_fiber_radius_row_lookup keys r.1 (gridFiberVectors (d::rows)) mem] at h

def thickComponentTarget (ps : List FieldInterval) (p : FieldInterval) (shift : Int) : Option FieldInterval :=
  ps.find? fun t=>decide (t.1≤p.1+shift ∧ p.2+shift≤t.2)

theorem thick_component_shift {keys : List Int} {radius : Nat} {v : JointPoint} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues ((v::vs).map Prod.fst),q∈keys) {q : Int} {p : FieldInterval}
    (mem : p∈radiusFiberList keys radius vs q) {a b : Int}
    (move : (a=0 ∧ b=0) ∨ (a=v.1 ∧ b=v.2) ∨ (a= -v.1 ∧ b= -v.2)) :
    ∃ t∈radiusFiberList keys radius (v::vs) (q+a),t.1≤p.1+b ∧ p.2+b≤t.2 := by
  have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
    intro q h
    exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
  have width := (unit_fiber_radius_thick_valid keys radius vs q).1 p mem
  let dest := radiusFiberList keys radius (v::vs) (q+a)
  have ordered := (unit_fiber_radius_thick_valid keys radius (v::vs) (q+a)).2
  have all : ∀ x,p.1+b≤x→x≤p.2+b-1→unitIntervalUnion dest x := by
    intro x low high
    have old : unitIntervalUnion (radiusFiberList keys radius vs q) (x-b) := ⟨p,mem,by omega,by omega⟩
    obtain ⟨y,actual,near⟩ := (unit_fiber_radius_exact keys radius vs sub q (x-b)).mp old
    have reach : pointScore (v::vs) (q+a) (y+b) := by
      apply (point_score_cons v vs _ _).mpr
      rcases move with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl (by simpa using actual)
      · exact Or.inr (Or.inl (by simpa using actual))
      · exact Or.inr (Or.inr (by simpa using actual))
    exact (unit_fiber_radius_exact keys radius (v::vs) cover (q+a) x).mpr
      ⟨y+b,reach,by rwa [show x-(y+b)=x-b-y by ring]⟩
  obtain ⟨t,tm,lo,hi⟩ := unit_interval_connected_contains ordered (p.1+b) (p.2+b-1) (by omega) all
  exact ⟨t,tm,lo,by omega⟩

theorem thick_component_target_exact {keys : List Int} {radius : Nat} {v : JointPoint} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues ((v::vs).map Prod.fst),q∈keys) {q : Int} {p : FieldInterval}
    (mem : p∈radiusFiberList keys radius vs q) {a b : Int}
    (move : (a=0 ∧ b=0) ∨ (a=v.1 ∧ b=v.2) ∨ (a= -v.1 ∧ b= -v.2)) :
    ∃ t,thickComponentTarget (radiusFiberList keys radius (v::vs) (q+a)) p b=some t ∧
      ∀ y,p.1+(radius:Int)≤y→y≤p.2-1-(radius:Int)→
        t.1+(radius:Int)≤y+b ∧ y+b≤t.2-1-(radius:Int) := by
  obtain ⟨t,tm,lo,hi⟩ := thick_component_shift cover mem move
  let ps := radiusFiberList keys radius (v::vs) (q+a)
  cases hit : thickComponentTarget ps p b with
  | none =>
    have bad := List.find?_eq_none.mp hit t tm
    simp [lo,hi] at bad
  | some u =>
    have bounds : u.1≤p.1+b ∧ p.2+b≤u.2 := by
      exact decide_eq_true_eq.mp (List.find?_some (p:=fun t : FieldInterval=>decide (t.1≤p.1+b ∧ p.2+b≤t.2)) hit)
    exact ⟨u,rfl,fun y low high=>⟨by omega,by omega⟩⟩

theorem bounded_thick_grid_complete {rs : Ramps} {rows : GridRows} {r : Ramp}
    (hr : r∈rs) (positive : 0<r.2) (fit : SampleFits rs (perturbedRows rows))
    (unique : (rows.map Prod.fst).Nodup)
    (keys : List Int) (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys) :
    let vs := gridFiberVectors rows
    boundedUnitFiberRunRadius ((((thickFiberCap rs,keys),jointRadius vs+r.1+1),r.1),vs)=
      some (unitFiberRunRadius keys r.1 vs) :=
  bounded_unit_radius_complete cover le_rfl (thick_grid_prefix_width hr positive fit unique keys cover)

#print axioms grid_fiber_realized
#print axioms thick_grid_component_width
#print axioms thick_grid_prefix_width
#print axioms thick_component_target_exact
#print axioms bounded_thick_grid_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

