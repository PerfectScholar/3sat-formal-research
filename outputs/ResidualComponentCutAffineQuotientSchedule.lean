import ResidualComponentCutAffineQuotient

/-! Saturate the signed residual with the affine consequences certified by each batch. -/
namespace CanonicalResidual.ComponentCutAffineQuotient

open Cslib.Logic.PL Cslib.Complexity Finset
open SemanticSupport
open ComponentCutLocalClosure (Stage StateBound)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

abbrev Result := Bool × List ParityReach.Edge

def pinAll (f : CNF Nat) (ps : Clause Nat) : CNF Nat := (f.restrictList ps).dedup

def afterReport (p : CNF Nat × Result) : Stage :=
  if !p.2.1 then (true,[[]])
  else if p.2.2.isEmpty then (true,p.1)
  else
    let units := pins p.2.2
    if units.isEmpty then (false,BinaryQuotient.contract p.1 (links p.2.2))
    else (false,pinAll p.1 units)

def affineStep (f : CNF Nat) : Stage := afterReport (f,report f)

def step (s : Stage) : Stage :=
  if s.1 then s else affineStep (ComponentCutSignedQuotient.prepare s.2)

def prepareState (f : CNF Nat) : Stage :=
  step^[f.distinctVars.length+1] (ComponentCutLocalClosure.start f)

def prepare (f : CNF Nat) : CNF Nat := (prepareState f).2

inductive Wave (f : CNF Nat) : Stage → Prop
  | conflict (dead : (report f).1 = false) : Wave f (true,[[]])
  | fixed (quiet : report f = (true,[])) : Wave f (true,f)
  | pinned (somePin : pins (report f).2 ≠ []) : Wave f (false,pinAll f (pins (report f).2))
  | merged (someLink : links (report f).2 ≠ []) :
      Wave f (false,BinaryQuotient.contract f (links (report f).2))

theorem affine_cases (f : CNF Nat) : Wave f (affineStep f) := by
  cases live : (report f).1 with
  | false => simpa [affineStep,afterReport,live] using Wave.conflict live
  | true =>
    cases jobs : (report f).2 with
    | nil =>
      have quiet : report f = (true,[]) := Prod.ext live jobs
      simpa [affineStep,afterReport,live,jobs] using Wave.fixed quiet
    | cons e es =>
      have jobsLive : (report f).2 ≠ [] := by rw [jobs]; simp
      have notEmpty : (report f).2.isEmpty = false :=
        Bool.eq_false_iff.mpr (fun h => jobsLive (List.isEmpty_iff.mp h))
      by_cases noPin : pins (report f).2 = []
      · have someLink : links (report f).2 ≠ [] := by
          intro noLink
          have total := split_length (report f).2
          rw [noPin,noLink,jobs] at total
          simp at total
        simpa only [affineStep,afterReport,live,Bool.not_true,Bool.false_eq_true,ite_false,
          notEmpty,noPin,List.isEmpty_nil,ite_true] using Wave.merged (f := f) someLink
      · have pinLive : (pins (report f).2).isEmpty = false :=
          Bool.eq_false_iff.mpr (fun h => noPin (List.isEmpty_iff.mp h))
        simpa only [affineStep,afterReport,live,Bool.not_true,Bool.false_eq_true,ite_false,
          notEmpty,pinLive] using Wave.pinned (f := f) noPin

private theorem pin_vars (f : CNF Nat) (ps : Clause Nat) :
    (pinAll f ps).vars.toFinset ⊆ f.vars.toFinset \ (ps.map Prod.fst).toFinset := by
  intro v hv
  apply CNF.vars_restrictList_subset f ps
  exact List.mem_toFinset.mpr (SignedSaturation.dedup_names _ (List.mem_toFinset.mp hv))

private theorem pin_strict {f : CNF Nat} (hit : pins (report f).2 ≠ []) :
    (pinAll f (pins (report f).2)).numVars < f.numVars := by
  obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ hit
  let ps := pins (report f).2
  have old : l.1 ∈ f.vars.toFinset := List.mem_toFinset.mpr (pin_live used)
  have forced : l.1 ∈ (ps.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem used)
  have sub : (pinAll f ps).vars.toFinset ⊆ f.vars.toFinset :=
    fun _ h => (Finset.mem_sdiff.mp (pin_vars f ps h)).1
  have apart : (pinAll f ps).vars.toFinset ≠ f.vars.toFinset := by
    intro equal
    exact (Finset.mem_sdiff.mp (pin_vars f ps (equal ▸ old))).2 forced
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,apart⟩)

private theorem contract_names (f : CNF Nat) (es : List ParityReach.Edge) :
    (BinaryQuotient.contract f es).vars ⊆ f.vars :=
  fun _ h => HornPair.quotientWith_names _ _ (HornPair.clean_names _ (SignedSaturation.dedup_names _ h))

private theorem merge_strict {f : CNF Nat} (hit : links (report f).2 ≠ []) :
    (BinaryQuotient.contract f (links (report f).2)).numVars < f.numVars := by
  obtain ⟨⟨u,v,b⟩,used⟩ := List.exists_mem_of_ne_nil _ hit
  obtain ⟨hu,hv,apart⟩ := link_live used
  exact (SignedSaturation.vars_bound (fun _ h => HornPair.clean_names _ (SignedSaturation.dedup_names _ h))).trans_lt
    (HornPair.quotientWith_strict used hu hv apart)

theorem wave_sat {f : CNF Nat} {s : Stage} (outcome : Wave f s) :
    s.2.Satisfiable ↔ f.Satisfiable := by
  cases outcome with
  | conflict lost =>
    have empty : ¬ CNF.Satisfiable ([[]] : CNF Nat) := CNF.not_satisfiable_of_nil_mem (by simp)
    simp only [empty,report_refutes lost]
  | fixed => rfl
  | pinned =>
    exact (PairComponents.Barrier.dedup_sat _).trans
      (restrict_forced _ (fun _ model _ used => pins_sound used model))
  | merged => exact contract_sat f

private theorem restriction_width {w : Nat} (f : CNF Nat) (ps : Clause Nat) (shape : RowBound f w) :
    RowBound (f.restrictList ps) w := by
  induction ps generalizing f with
  | nil => exact shape
  | cons l ls ih => exact ih _ (restrict_bound shape l.1 l.2)

theorem wave_bounds {f : CNF Nat} {s : Stage} (outcome : Wave f s)
    (shape : RowBound f 3) (nd : f.Nodup) :
    RowBound s.2 3 ∧ s.2.Nodup ∧ s.2.vars ⊆ f.vars := by
  cases outcome with
  | conflict => simp [RowBound,CNF.vars]
  | fixed => exact ⟨shape,nd,List.Subset.refl _⟩
  | pinned =>
    refine ⟨?_,List.nodup_dedup _,?_⟩
    · exact fun r h => restriction_width f _ shape r (List.mem_dedup.mp h)
    · exact fun _ used => List.mem_toFinset.mp
        (Finset.mem_sdiff.mp (pin_vars f _ (List.mem_toFinset.mpr used))).1
  | merged =>
    refine ⟨?_,List.nodup_dedup _,contract_names f _⟩
    exact fun r used => HornPair.clean_width _ 3
      (HornPair.quotientWith_width f _ 3 shape) r (List.mem_dedup.mp used)

theorem wave_shrinks {f : CNF Nat} {s : Stage} (outcome : Wave f s) (continues : s.1 = false) :
    s.2.numVars < f.numVars := by
  cases outcome with
  | conflict | fixed => contradiction
  | pinned hit => exact pin_strict hit
  | merged hit => exact merge_strict hit

theorem step_stopped {s : Stage} (done : s.1 = true) : step s = s := by simp [step,done]

private theorem signed_source (f : CNF Nat) :
    (ComponentCutSignedQuotient.prepare f).vars ⊆ f.vars := by
  rcases ComponentCutSignedQuotient.prepare_state_bound f with ⟨_,_,sub⟩ | same
  · exact sub
  · unfold ComponentCutSignedQuotient.prepare
    rw [same]

theorem step_bound {f : CNF Nat} {s : Stage} (bound : StateBound f s) : StateBound f (step s) := by
  rcases bound with ⟨width,nd,source⟩ | rfl
  · cases h : s.1 with
    | true => rw [step_stopped h]; exact Or.inl ⟨width,nd,source⟩
    | false =>
      let g := ComponentCutSignedQuotient.prepare s.2
      have unique : g.Nodup := by
        rcases ComponentCutSignedQuotient.prepare_state_bound s.2 with ⟨_,nodup,_⟩ | same
        · exact nodup
        · unfold g ComponentCutSignedQuotient.prepare
          rw [same]
          exact nd
      obtain ⟨good,distinct,sub⟩ := wave_bounds (affine_cases g)
        (ComponentCutSignedQuotient.prepare_width width) unique
      have stepEq : step s = affineStep g := by simp [step,h,g]
      rw [stepEq]
      exact Or.inl ⟨good,distinct,fun _ h => source (signed_source s.2 (sub h))⟩
  · exact Or.inr (step_stopped rfl)

theorem step_shrinks {s : Stage} (active : s.1 = false) (continues : (step s).1 = false) :
    (step s).2.numVars < s.2.numVars := by
  have same : step s = affineStep (ComponentCutSignedQuotient.prepare s.2) := by simp [step,active]
  rw [same] at continues ⊢
  exact (wave_shrinks (affine_cases _) continues).trans_le (SignedSaturation.vars_bound (signed_source _))

theorem prepare_stopped (f : CNF Nat) : (prepareState f).1 = true := by
  apply ComponentCutSignedQuotient.stopped_after_of step (fun h => step_stopped h) (fun h h' => step_shrinks h h')
  rw [CNF.length_distinctVars]
  unfold ComponentCutLocalClosure.start
  split
  · exact (SignedSaturation.vars_bound (SignedSaturation.dedup_names f)).trans_lt (Nat.lt_succ_self _)
  · exact Nat.lt_succ_self _

private theorem width_at {f : CNF Nat} (width : RowBound f 3) (n : Nat) :
    RowBound (step^[n] (ComponentCutLocalClosure.start f)).2 3 := by
  have trace (i : Nat) : StateBound f (step^[i] (ComponentCutLocalClosure.start f)) := by
    induction i with
    | zero => exact ComponentCutLocalClosure.start_bound f
    | succ i ih => rw [Function.iterate_succ_apply']; exact step_bound ih
  rcases trace n with ⟨short,_,_⟩ | same
  · exact short
  · rw [same]
    exact width

theorem prepare_width {f : CNF Nat} (width : RowBound f 3) : RowBound (prepare f) 3 :=
  width_at width _

def Fixed (f : CNF Nat) : Prop :=
  f = [[]] ∨ (ComponentCutSignedQuotient.Fixed f ∧ report f = (true,[]))

private theorem terminal_wave {g : CNF Nat} {s : Stage} (outcome : Wave g s)
    (legacy : ComponentCutSignedQuotient.Fixed g) (done : s.1 = true) : Fixed s.2 := by
  cases outcome with
  | conflict => exact Or.inl rfl
  | fixed quiet => exact Or.inr ⟨legacy,quiet⟩
  | pinned | merged => contradiction

theorem prepare_fixed {f : CNF Nat} (width : RowBound f 3) : Fixed (prepare f) := by
  have trace (i : Nat) : (step^[i] (ComponentCutLocalClosure.start f)).1 = true →
      Fixed (step^[i] (ComponentCutLocalClosure.start f)).2 := by
    induction i with
    | zero => simp [ComponentCutLocalClosure.start,(ComponentCutLocalClosure.widthCheck_iff f).mpr width]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      let s := step^[i] (ComponentCutLocalClosure.start f)
      change (step s).1 = true → Fixed (step s).2
      cases h : s.1 with
      | true => rw [step_stopped h]; exact ih
      | false =>
        have same : step s = affineStep (ComponentCutSignedQuotient.prepare s.2) := by simp [step,h]
        rw [same]
        exact terminal_wave (affine_cases _) (ComponentCutSignedQuotient.prepare_fixed (width_at width i))
  exact trace _ (prepare_stopped f)

theorem step_sat (s : Stage) : (step s).2.Satisfiable ↔ s.2.Satisfiable := by
  by_cases done : s.1 = true
  · rw [step_stopped done]
  · have same : step s = affineStep (ComponentCutSignedQuotient.prepare s.2) := by simp [step,done]
    rw [same]
    exact (wave_sat (affine_cases _)).trans (ComponentCutSignedQuotient.prepare_sat _)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have trace (i : Nat) : (step^[i] (ComponentCutLocalClosure.start f)).2.Satisfiable ↔ f.Satisfiable := by
    induction i with
    | zero =>
      rw [Function.iterate_zero_apply,ComponentCutLocalClosure.start]
      split
      · exact PairComponents.Barrier.dedup_sat f
      · rfl
    | succ i ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih
  exact trace _

end CanonicalResidual.ComponentCutAffineQuotient
