import ResidualComponentCutLocalClosureLower

/-! The stopped formula already contains all short learned rows and has no admissible pivot. -/
namespace CanonicalResidual.ComponentCutLocalClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width
open ProjectionWidth.NarrowAffine (narrow narrow_mem)

theorem learned_keeps (f : CNF Nat) : f ⊆ learned f :=
  fun _ h => List.mem_dedup.mpr (List.mem_append_left _ h)

private theorem learned_inside (f : CNF Nat) :
    learned f ⊆ f ++ GuardResolutionChains.close (GuardResolutionChains.prepare f) := by
  intro r h
  rcases List.mem_append.mp (List.mem_dedup.mp h) with prior | derived
  · exact List.mem_append_left _ prior
  · exact List.mem_append_right _ (List.mem_filter.mp derived).1

private theorem narrow_mono {f g : CNF Nat} (sub : f ⊆ g) : narrow f ⊆ narrow g := by
  intro r hr
  obtain ⟨p,hp,q,hq,pair⟩ := narrow_mem.mp hr
  exact narrow_mem.mpr ⟨p,sub hp,q,sub hq,pair⟩

private theorem close_learned_inside (f : CNF Nat) :
    GuardResolutionChains.close (GuardResolutionChains.prepare (learned f)) ⊆
      GuardResolutionChains.close (GuardResolutionChains.prepare f) := by
  let p := GuardResolutionChains.prepare (learned f)
  let all := GuardResolutionChains.close (GuardResolutionChains.prepare f)
  have rounds (n : Nat) : GuardResolutionChains.atRound p n ⊆ all := by
    induction n with
    | zero => simp [GuardResolutionChains.atRound]
    | succ n ih =>
      intro r hr
      change r ∈ (GuardResolutionChains.step p)^[n+1] [] at hr
      rw [Function.iterate_succ_apply'] at hr
      have seen := List.contains_iff_mem.mp (List.mem_filter.mp hr).2
      rcases List.mem_append.mp seen with prior | found
      · exact ih prior
      · have grows : p.1 ++ GuardResolutionChains.atRound p n ⊆ f ++ all := by
          intro c hc
          rcases List.mem_append.mp hc with source | similar
          · exact learned_inside f source
          · exact List.mem_append_right _ (ih similar)
        exact GuardResolutionChains.close_resolves f (narrow_mono grows found)
  change GuardResolutionChains.close p ⊆ all
  have same : GuardResolutionChains.close p = GuardResolutionChains.atRound p p.2.length :=
    GuardResolutionChains.settle_eq p p.2.length []
  rw [same]
  exact rounds p.2.length

theorem learned_absorbs (f : CNF Nat) : learned (learned f) ⊆ learned f := by
  intro r h
  rcases List.mem_append.mp (List.mem_dedup.mp h) with prior | learnedAgain
  · exact prior
  · obtain ⟨available,short⟩ := List.mem_filter.mp learnedAgain
    exact List.mem_dedup.mpr (List.mem_append_right _
      (List.mem_filter.mpr ⟨close_learned_inside f available,short⟩))

private theorem closed_after {s : Stage} (stable : s.1 = true → learned s.2 ⊆ s.2)
    (n : Nat) : (step^[n] s).1 = true → learned (step^[n] s).2 ⊆ (step^[n] s).2 := by
  induction n with
  | zero => exact stable
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let prev := step^[n] s
    change (step prev).1 = true → learned (step prev).2 ⊆ (step prev).2
    cases done : prev.1 with
    | true => rw [step_stopped done]; exact ih
    | false =>
      cases h : BoundedPivot.pick (learned prev.2) with
      | none => rw [step_none done h]; exact fun _ => learned_absorbs _
      | some v => rw [step_some done h]; simp

def Fixed (f : CNF Nat) : Prop :=
  RowBound f 3 ∧ learned f ⊆ f ∧ BoundedPivot.pick f = none

theorem prepare_fixed {f : CNF Nat} (width : RowBound f 3) : Fixed (prepare f) := by
  refine ⟨prepare_width width,?_,prepare_no_pivot width⟩
  exact closed_after (s := start f) (by simp [start,(widthCheck_iff f).mpr width]) _ (prepare_stopped f)

theorem every_fixed_depth_misses_fixed_residual (k : Nat) :
    ∃ g : CNF Nat, Fixed g ∧ ¬ g.Satisfiable ∧
      GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.solve k g = none := by
  obtain ⟨bad,width,unsat,miss⟩ := every_fixed_depth_pipeline_incomplete k
  exact ⟨prepare bad,prepare_fixed width,fun model => unsat ((prepare_sat bad).mp model),miss⟩

theorem P_eq_NP_of_fixed_solver (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, Fixed f → (ask f = true ↔ f.Satisfiable))
    {InputType : Type} (enc : InputType ↪ List Bool) : P enc = NP enc := by
  let decideThree (f : CNF Nat) := if widthCheck f then ask (prepare f) else false
  have code : ComputableInPolyTime decideThree encCNF encBool :=
    widthCheck_poly.ite (native.comp prepare_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideThree code _ enc
  intro f
  change decideThree f = true ↔ RowBound f 3 ∧ f.Satisfiable
  rw [← widthCheck_iff]
  by_cases width : widthCheck f = true
  · simpa [decideThree,width] using
      (correct (prepare f) (prepare_fixed ((widthCheck_iff f).mp width))).trans (prepare_sat f)
  · simp [decideThree,width]

end CanonicalResidual.ComponentCutLocalClosure
