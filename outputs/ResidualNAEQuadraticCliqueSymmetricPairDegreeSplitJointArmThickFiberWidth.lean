import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberAnchors

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def thickFiberCap (rs : Ramps) : Nat := (2*(rs.length+1))^2

theorem point_score_second_value (vs : List JointPoint) {q x : Int}
    (hit : pointScore vs q x) : x∈fieldValues (vs.map Prod.snd) := by
  induction vs generalizing q x with
  | nil =>
    have eq : q=0 ∧ x=0 := by simpa [pointScore,jointPoints,Prod.mk.injEq] using hit
    simp [fieldValues,eq.2]
  | cons v vs ih =>
    apply (extend_values_mem v.2 _ x).mpr
    rcases (point_score_cons v vs q x).mp hit with a | b | c
    · exact ⟨x,ih a,Or.inl rfl⟩
    · exact ⟨x-v.2,ih b,Or.inr (Or.inl (by omega))⟩
    · exact ⟨x+v.2,ih c,Or.inr (Or.inr (by omega))⟩

theorem thick_fiber_width {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup)
    (keys : List Int) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys)
    (subset : ∀ x∈fieldValues (vs.map Prod.snd),x∈fieldValues (bs.map Prod.snd)) (q : Int) :
    (radiusFiberList keys r.1 vs q).length≤thickFiberCap rs := by
  let ps := radiusFiberList keys r.1 vs q
  let anchors := ps.map fun p=>p.1+(r.1:Int)
  have valid := unit_fiber_radius_thick_valid keys r.1 vs q
  have ordered : anchors.Pairwise (fun x y=>x+((2*r.1:Nat):Int)<y) := by
    apply List.pairwise_map.mpr
    apply valid.2.imp_of_mem
    intro p q hp hq gap
    have wide := valid.1 p hp
    push_cast at *
    omega
  have separated := ordered_anchor_gap (2*r.1) anchors ordered
  have reachable : ∀ x∈anchors,x∈fieldValues (bs.map Prod.snd) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have actual := (radius_fiber_endpoints_actual keys r.1 vs cover hp).1
    exact subset _ (point_score_second_value vs actual)
  have count := separated_field_width hr positive fit unique anchors separated.1 reachable separated.2
  simpa [anchors,ps,thickFiberCap] using count

def RadiusFiberPrefixBound (cap : Nat) (keys : List Int) (radius : Nat) : List JointPoint→Prop
  | [] => True
  | v::vs => (∀ row∈unitFiberRunRadius keys radius (v::vs),row.2.length≤cap) ∧
      RadiusFiberPrefixBound cap keys radius vs

theorem thick_fiber_prefix_width {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup)
    (keys : List Int) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys)
    (subset : ∀ x∈fieldValues (vs.map Prod.snd),x∈fieldValues (bs.map Prod.snd)) :
    RadiusFiberPrefixBound (thickFiberCap rs) keys r.1 vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_,?_⟩
    · intro row mem
      have h := thick_fiber_width hr positive fit unique keys (v::vs) cover subset row.1
      unfold radiusFiberList at h
      rwa [unit_fiber_radius_row_lookup keys r.1 (v::vs) mem] at h
    · apply ih
      · intro q h
        exact cover q ((extend_values_mem v.1 _ _).mpr ⟨q,h,Or.inl rfl⟩)
      · intro x h
        exact subset x ((extend_values_mem v.2 _ _).mpr ⟨x,h,Or.inl rfl⟩)

theorem radius_fiber_endpoint_bit_bound {keys : List Int} {radius : Nat} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys)
    {q : Int} {p : FieldInterval} (mem : p∈radiusFiberList keys radius vs q) :
    p.1.natAbs≤jointRadius vs+radius+1 ∧ p.2.natAbs≤jointRadius vs+radius+1 := by
  have both := radius_fiber_endpoints_actual keys radius vs cover mem
  have lo := (joint_point_radius vs both.1).2
  have hi := (joint_point_radius vs both.2).2
  omega

theorem bounded_unit_radius_complete {ctx : UnitFiberBudget} {radius : Nat} {vs : List JointPoint}
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈ctx.1.2)
    (limit : jointRadius vs+radius+1≤ctx.2)
    (width : RadiusFiberPrefixBound ctx.1.1 ctx.1.2 radius vs) :
    boundedUnitFiberRunRadius ((ctx,radius),vs)=some (unitFiberRunRadius ctx.1.2 radius vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈ctx.1.2 := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    have rad : jointRadius (v::vs)=max v.1.natAbs v.2.natAbs+jointRadius vs := rfl
    have tail := ih sub (by omega) width.2
    have guard : (unitFiberRunRadius ctx.1.2 radius (v::vs)).all (unitFiberGuard ctx.1.1 ctx.2)=true := by
      apply List.all_eq_true.mpr
      intro row mem
      simp only [unitFiberGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      refine ⟨width.1 row mem,?_⟩
      intro p hp
      have h : p∈radiusFiberList ctx.1.2 radius (v::vs) row.1 := by
        unfold radiusFiberList
        rwa [unit_fiber_radius_row_lookup ctx.1.2 radius (v::vs) mem]
      have bounds := radius_fiber_endpoint_bit_bound cover h
      simp [thickEndpointOK,bounds.1.trans limit,bounds.2.trans limit]
    change boundedUnitFiberStep ctx (boundedUnitFiberRunRadius ((ctx,radius),vs)) v=_
    rw [tail]
    change (unitFiberUpdate ctx.1.2 v (unitFiberRunRadius ctx.1.2 radius vs)).all
      (unitFiberGuard ctx.1.1 ctx.2)=true at guard
    simp [boundedUnitFiberStep,unitFiberRunRadius,guard]

theorem bounded_thick_fiber_complete {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup)
    (keys : List Int) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys)
    (subset : ∀ x∈fieldValues (vs.map Prod.snd),x∈fieldValues (bs.map Prod.snd)) :
    boundedUnitFiberRunRadius ((((thickFiberCap rs,keys),jointRadius vs+r.1+1),r.1),vs)=
      some (unitFiberRunRadius keys r.1 vs) :=
  bounded_unit_radius_complete cover le_rfl (thick_fiber_prefix_width hr positive fit unique keys vs cover subset)

#print axioms thick_fiber_width
#print axioms thick_fiber_prefix_width
#print axioms bounded_unit_radius_complete
#print axioms bounded_thick_fiber_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
