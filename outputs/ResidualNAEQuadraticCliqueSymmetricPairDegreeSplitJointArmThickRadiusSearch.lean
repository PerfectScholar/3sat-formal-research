import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickRadiusRefine

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev ThickRadiusContext := (Ramps×List Int)×GridRows
abbrev RadiusBounds := Nat×Nat

def radiusContextReady (ctx : ThickRadiusContext) (radius : Nat) : Bool :=
  thickGeometryReady ctx.1.1 radius ctx.1.2 ctx.2

def radiusSearchStep (ctx : ThickRadiusContext) (state : RadiusBounds) : RadiusBounds :=
  if state.1<state.2 then
    let mid := (state.1+state.2)/2
    if radiusContextReady ctx mid then (state.1,mid) else (mid+1,state.2)
  else state

def radiusSearchRun (ctx : ThickRadiusContext) (upper : Nat) : RadiusBounds :=
  (radiusSearchStep ctx)^[upper.size] (0,upper)

def minimumThickRadius (ctx : ThickRadiusContext) (upper : Nat) : Option Nat :=
  if radiusContextReady ctx upper then some (radiusSearchRun ctx upper).1 else none

def RadiusSearchInvariant (ctx : ThickRadiusContext) (upper : Nat) (state : RadiusBounds) : Prop :=
  state.1 ≤ state.2 ∧ state.2 ≤ upper ∧ radiusContextReady ctx state.2=true ∧
    ∀ k<state.1,radiusContextReady ctx k=false

theorem radius_search_step_interval (ctx : ThickRadiusContext) (state : RadiusBounds) (ordered : state.1 ≤ state.2) :
    state.1 ≤ (radiusSearchStep ctx state).1 ∧ (radiusSearchStep ctx state).1 ≤ (radiusSearchStep ctx state).2 ∧
      (radiusSearchStep ctx state).2 ≤ state.2 := by
  unfold radiusSearchStep
  split
  · dsimp only
    split <;> dsimp <;> omega
  · exact ⟨le_rfl,ordered,le_rfl⟩

theorem radius_search_step_invariant {ctx : ThickRadiusContext} {upper : Nat} {state : RadiusBounds}
    (mono : ∀ a b,a ≤ b → radiusContextReady ctx a=true → radiusContextReady ctx b=true)
    (inv : RadiusSearchInvariant ctx upper state) :
    RadiusSearchInvariant ctx upper (radiusSearchStep ctx state) := by
  have bounds := radius_search_step_interval ctx state inv.1
  unfold RadiusSearchInvariant at *
  refine ⟨bounds.2.1,bounds.2.2.trans inv.2.1,?_,?_⟩
  · unfold radiusSearchStep
    split
    · dsimp only
      split
      · assumption
      · exact inv.2.2.1
    · exact inv.2.2.1
  · unfold radiusSearchStep
    split
    · rename_i smaller
      dsimp only
      split
      · exact inv.2.2.2
      · rename_i no
        intro k hk
        have le : k ≤ (state.1+state.2)/2 := by dsimp at hk; omega
        apply Bool.eq_false_iff.mpr
        intro yes
        exact no (mono k _ le yes)
    · exact inv.2.2.2

theorem radius_search_step_shrinks (ctx : ThickRadiusContext) (state : RadiusBounds) :
    2*((radiusSearchStep ctx state).2-(radiusSearchStep ctx state).1) ≤ state.2-state.1 := by
  unfold radiusSearchStep
  split
  · dsimp only
    split <;> dsimp <;> omega
  · omega

theorem radius_search_iter_bound (ctx : ThickRadiusContext) (state : RadiusBounds) (fuel : Nat) :
    2^fuel*(((radiusSearchStep ctx)^[fuel] state).2-((radiusSearchStep ctx)^[fuel] state).1) ≤ state.2-state.1 := by
  induction fuel with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let s := (radiusSearchStep ctx)^[n] state
    have shrink := radius_search_step_shrinks ctx s
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ shrink).trans ih

theorem radius_search_run_bounds (ctx : ThickRadiusContext) (upper : Nat) :
    (radiusSearchRun ctx upper).1 ≤ (radiusSearchRun ctx upper).2 ∧
      (radiusSearchRun ctx upper).2 ≤ upper := by
  unfold radiusSearchRun
  generalize upper.size=n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := radius_search_step_interval ctx _ ih.1
    exact ⟨h.2.1,h.2.2.trans ih.2⟩

theorem radius_search_run_singleton (ctx : ThickRadiusContext) (upper : Nat) :
    (radiusSearchRun ctx upper).1=(radiusSearchRun ctx upper).2 := by
  have bound := radius_search_iter_bound ctx (0,upper) upper.size
  have limit := Nat.lt_size_self upper
  have ordered := (radius_search_run_bounds ctx upper).1
  change 2^upper.size*((radiusSearchRun ctx upper).2-(radiusSearchRun ctx upper).1) ≤ upper-0 at bound
  by_contra neq
  have pos : 1 ≤ (radiusSearchRun ctx upper).2-(radiusSearchRun ctx upper).1 := by omega
  have bad := Nat.mul_le_mul_left (2^upper.size) pos
  omega

theorem radius_search_run_invariant {ctx : ThickRadiusContext} {upper : Nat}
    (mono : ∀ a b,a ≤ b → radiusContextReady ctx a=true → radiusContextReady ctx b=true)
    (ready : radiusContextReady ctx upper=true) :
    RadiusSearchInvariant ctx upper (radiusSearchRun ctx upper) := by
  have start : RadiusSearchInvariant ctx upper (0,upper) :=
    ⟨by omega,le_rfl,ready,by intro k h; omega⟩
  unfold radiusSearchRun
  generalize upper.size=n
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact radius_search_step_invariant mono ih

theorem minimum_thick_radius_exact {ctx : ThickRadiusContext} {upper chosen : Nat}
    (cover : ∀ q∈fieldValues ((gridFiberVectors ctx.2).map Prod.fst),q∈ctx.1.2)
    (hit : minimumThickRadius ctx upper=some chosen) :
    chosen ≤ upper ∧ radiusContextReady ctx chosen=true ∧
      ∀ k<chosen,radiusContextReady ctx k=false := by
  have mono : ∀ a b,a ≤ b → radiusContextReady ctx a=true → radiusContextReady ctx b=true :=
    fun _ _ le h=>thick_geometry_ready_mono cover le h
  by_cases ready : radiusContextReady ctx upper=true
  · have eq : (radiusSearchRun ctx upper).1=chosen := by simpa [minimumThickRadius,ready] using hit
    have inv := radius_search_run_invariant mono ready
    have one := radius_search_run_singleton ctx upper
    rw [eq] at one
    unfold RadiusSearchInvariant at inv
    rw [eq,← one] at inv
    exact ⟨inv.2.1,inv.2.2.1,inv.2.2.2⟩
  · simp [minimumThickRadius,ready] at hit

theorem minimum_thick_radius_complete {ctx : ThickRadiusContext} {upper : Nat}
    (ready : radiusContextReady ctx upper=true) :
    ∃ chosen,minimumThickRadius ctx upper=some chosen := by
  exact ⟨(radiusSearchRun ctx upper).1,by simp [minimumThickRadius,ready]⟩

theorem minimum_thick_radius_le_any {ctx : ThickRadiusContext} {upper chosen other : Nat}
    (cover : ∀ q∈fieldValues ((gridFiberVectors ctx.2).map Prod.fst),q∈ctx.1.2)
    (hit : minimumThickRadius ctx upper=some chosen) (ready : radiusContextReady ctx other=true) :
    chosen ≤ other := by
  have h := minimum_thick_radius_exact cover hit
  by_contra bad
  have no := h.2.2 other (by omega)
  rw [ready] at no
  contradiction

theorem thick_component_state_lookup {keys : List Int} {radius : Nat} {vs : List JointPoint} {k : ThickComponentId}
    (mem : k∈thickComponentStates (unitFiberRunRadius keys radius vs)) :
    k.2∈radiusFiberList keys radius vs k.1 := by
  unfold thickComponentStates at mem
  rw [List.mem_dedup] at mem
  obtain ⟨row,rm,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp hm
  unfold radiusFiberList
  rw [unit_fiber_radius_row_lookup keys radius vs rm]
  exact pm

theorem minimum_thick_radius_retains_affine {ctx : ThickRadiusContext} {upper chosen other : Nat}
    (cover : ∀ q∈fieldValues ((gridFiberVectors ctx.2).map Prod.fst),q∈ctx.1.2)
    (hit : minimumThickRadius ctx upper=some chosen) (ready : radiusContextReady ctx other=true)
    (pass : (thickComponentStates (unitFiberRunRadius ctx.1.2 other (gridFiberVectors ctx.2))).all
      (thickComponentReady ctx.1.1 other)=true) :
    (thickComponentStates (unitFiberRunRadius ctx.1.2 chosen (gridFiberVectors ctx.2))).all
      (thickComponentReady ctx.1.1 chosen)=true := by
  have le := minimum_thick_radius_le_any cover hit ready
  apply List.all_eq_true.mpr
  intro k km
  have mem := thick_component_state_lookup km
  have all (t : FieldInterval) (tm : t∈radiusFiberList ctx.1.2 other (gridFiberVectors ctx.2) k.1) :
      thickComponentReady ctx.1.1 other (k.1,t)=true :=
    List.all_eq_true.mp pass _ (thick_component_states_mem tm)
  exact thick_affine_radius_refines cover le all mem

#print axioms radius_search_step_shrinks
#print axioms radius_search_run_singleton
#print axioms minimum_thick_radius_exact
#print axioms minimum_thick_radius_le_any
#print axioms minimum_thick_radius_retains_affine

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
