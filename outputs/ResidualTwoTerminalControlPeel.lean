import ResidualPairedUnits

/-! The blind binary-pair pass exposes all four controls of the guarded SAT encoding. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def reveal : CNF Nat → CNF Nat := PairedUnits.reduce ∘ residual

def activatedBody (f : CNF Nat) : CNF Nat := (PhaseHardness.body f).restrict PhaseHardness.trigger true

def controlBits : List (Literal Nat) :=
  [(sourceName 0,false),(sourceName 1,true),(sourceName PhaseHardness.hub,true),
   (sourceName PhaseHardness.trigger,true)]

private theorem base_row_kept {f : CNF Nat} {r : Clause Nat} {σ : Nat → Bool}
    (present : r ∈ withoutSpokes (PhaseHardness.compile f) false true) (notTrue : r.eval σ = false) :
    r ∈ residual f := by
  simp only [residual,Function.comp_apply,compiledPhase_rows]
  by_contra missing
  have bad := deleted_base_row_true present missing σ
  simp [notTrue] at bad

theorem force_copy (f : CNF Nat) {v : Nat} {bit : Bool} (apart : v ≠ salt)
    (present : pinnedCopy v bit ⊆ withoutSpokes (PhaseHardness.compile f) false true) :
    (v,bit) ∈ PairedUnits.forced (residual f) := by
  have stay (s : Bool) : [(v,bit),(salt,s)] ∈ residual f := by
    apply base_row_kept (present (by cases s <;> simp [pinnedCopy]))
      (σ := fun w => if w = salt then !s else !bit)
    cases bit <;> cases s <;> simp [Clause.eval_cons,Literal.eval,apart]
  exact PairedUnits.forced_of_rows (stay false) (stay true)

private theorem hub_row (f : CNF Nat) : [(PhaseHardness.hub,true)] ∈ PhaseHardness.compile f := by
  simp only [PhaseHardness.compile,PhaseHardness.front,List.mem_append]
  exact .inl (.inl (.inr (by simp)))

private theorem first_three_forced (f : CNF Nat) :
    (sourceName 0,false) ∈ PairedUnits.forced (residual f) ∧
    (sourceName 1,true) ∈ PairedUnits.forced (residual f) ∧
    (sourceName PhaseHardness.hub,true) ∈ PairedUnits.forced (residual f) := by
  refine ⟨force_copy f (by decide) (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)),
    force_copy f (by decide) (fun _ h => List.mem_append_right _ h),force_copy f (by decide) ?_⟩
  intro r hr
  have belong : r ∈ payload (PhaseHardness.compile f) := by
    unfold payload
    refine List.mem_flatMap.mpr ⟨[(sourceName PhaseHardness.hub,true)],?_,hr⟩
    exact List.mem_map_of_mem (f := Clause.relabel sourceName) (hub_row f)
  exact List.mem_append_left _ (List.mem_append_left _ belong)

private def guardedTriggerRow : Clause Nat :=
  [(sourceName 0,true),(sourceName 1,false),(sourceName PhaseHardness.trigger,true)]

private theorem trigger_row_kept (f : CNF Nat) : guardedTriggerRow ∈ residual f := by
  apply base_row_kept (σ := fun w => w == sourceName 1)
  · have src : [(0,true),(1,false),(PhaseHardness.trigger,true)] ∈ PhaseHardness.compile f := by
      simp only [PhaseHardness.compile,PhaseHardness.front,List.mem_append]
      exact .inl (.inl (.inl (by decide)))
    have mapped : guardedTriggerRow ∈ (PhaseHardness.compile f).relabel sourceName :=
      List.mem_map_of_mem (f := Clause.relabel sourceName) src
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨guardedTriggerRow,mapped,by decide⟩))
  · decide

theorem controls_in_trail (f : CNF Nat) (noEmpty : [] ∉ reveal f) :
    ∀ l ∈ controlBits, l ∈ (PairedUnits.augment (residual f)).unitTrail := by
  have good : [] ∉ (PairedUnits.augment (residual f)).unitPropagate := noEmpty
  obtain ⟨left,right,hub⟩ := first_three_forced f
  have l₀ := PairedUnits.forced_in_trail (f := residual f) noEmpty left
  have l₁ := PairedUnits.forced_in_trail (f := residual f) noEmpty right
  have h := PairedUnits.forced_in_trail (f := residual f) noEmpty hub
  have trigger : (sourceName PhaseHardness.trigger,true) ∈ (PairedUnits.augment (residual f)).unitTrail := by
    have row : guardedTriggerRow ∈ PairedUnits.augment (residual f) := List.mem_append_right _ (trigger_row_kept f)
    apply PairedUnits.consequence_in_trail good row (by decide)
    intro x hx different
    simp only [guardedTriggerRow,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact l₀
    · exact l₁
    · exact (different rfl).elim
  intro l hl
  simp only [controlBits,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact l₀
  · exact l₁
  · exact h
  · exact trigger

theorem controls_absent (f : CNF Nat) (noEmpty : [] ∉ reveal f) :
    ∀ l ∈ controlBits, l.1 ∉ (reveal f).vars := by
  intro l required present
  have tr := controls_in_trail f noEmpty l required
  have changed : l.1 ∈ ((PairedUnits.augment (residual f)).restrictList
      (PairedUnits.augment (residual f)).unitTrail).vars := by
    simpa only [reveal,PairedUnits.reduce,Function.comp_apply,CNF.unitPropagate_eq_restrictList] using present
  have sub := CNF.vars_restrictList_subset (PairedUnits.augment (residual f)) _ (List.mem_toFinset.mpr changed)
  exact (Finset.mem_sdiff.mp sub).2 (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) tr))

private theorem residual_eval_active (f : CNF Nat) (a : Nat → Bool)
    (left : a (sourceName 0) = false) (right : a (sourceName 1) = true)
    (hub : a (sourceName PhaseHardness.hub) = true) (trigger : a (sourceName PhaseHardness.trigger) = true) :
    (residual f).eval a = true ↔ (activatedBody f).eval (a ∘ sourceName) = true := by
  rw [residual_eval,PhaseHardness.compile_eval]
  have triggerPin : (a ∘ sourceName) PhaseHardness.trigger = true := trigger
  rw [activatedBody,CNF.eval_restrict_of_eq triggerPin]
  simp [Function.comp_apply,left,right,hub,trigger]

set_option maxHeartbeats 500000 in
theorem reveal_eval (f : CNF Nat) (σ : Nat → Bool) (noEmpty : [] ∉ reveal f) :
    (reveal f).eval σ = true ↔ (activatedBody f).eval
      (CNF.applyAssignList (PairedUnits.augment (residual f)).unitTrail σ ∘ sourceName) = true := by
  let a := CNF.applyAssignList (PairedUnits.augment (residual f)).unitTrail σ
  have set (l : Literal Nat) (known : l ∈ controlBits) : a l.1 = l.2 :=
    CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars _) σ (controls_in_trail f noEmpty l known)
  have left : a (sourceName 0) = false := set (sourceName 0,false) (by simp [controlBits])
  have right : a (sourceName 1) = true := set (sourceName 1,true) (by simp [controlBits])
  have hub : a (sourceName PhaseHardness.hub) = true := set (sourceName PhaseHardness.hub,true) (by simp [controlBits])
  have trigger : a (sourceName PhaseHardness.trigger) = true := set (sourceName PhaseHardness.trigger,true) (by simp [controlBits])
  rw [reveal,Function.comp_apply,PairedUnits.reduce_eval]
  exact residual_eval_active f a left right hub trigger

theorem reveal_poly : ComputableInPolyTime reveal encCNF encCNF := PairedUnits.reduce_poly.comp residual_poly

theorem reveal_sat (f : CNF Nat) : (reveal f).Satisfiable ↔ f.Satisfiable := by
  rw [reveal,Function.comp_apply,PairedUnits.reduce_sat,residual_sat]

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.controls_in_trail
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.controls_absent
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reveal_eval
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reveal_poly
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reveal_sat
