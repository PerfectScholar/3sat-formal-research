import ResidualSignedChoiceHallCoverageAnchorUnitTransport
import ResidualSignedChoiceHallCoverageAnchorDoubleSaturationNative
import ResidualDenseLinearPaddingNative

/-! The linear-core obstruction survives both the covering quotient and repeated learning. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OccurrenceComponentCount (image normalize)
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad)

set_option maxHeartbeats 1800000

theorem learned_empty_under_linear {f g : CNF Nat} {name : Nat → Nat}
    (unique : UniqueRows f) (linear : HornPair.LinearThree g)
    (separate : Set.InjOn name {v | v ∈ f.vars}) (paired : IncludedUnder name f g) :
    learned f = [] := by
  by_contra nonempty
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨s,seed,flag,_⟩ := learned_spec.mp used
  obtain ⟨origin,fromF,_,sub⟩ := seed_origin seed
  have first : s.1.1 ∈ f.vars := CNF.mem_vars.mpr ⟨origin,fromF,s.1.2,sub List.mem_cons_self⟩
  have second : s.2.1 ∈ f.vars :=
    CNF.mem_vars.mpr ⟨origin,fromF,s.2.2,sub (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  let u := s.1.1
  let v := s.2.1
  let a := !s.1.2
  let b := !s.2.2
  have original : InScope f {v | v ∈ f.vars} := fun _ h => h
  have once := scope_restrict original u a
  have twice := scope_restrict once v b
  have rows₁ := included_restrict separate original paired first a
  have rows₂ := included_restrict separate once rows₁ second b
  have cleanF := unique_restrict (unique_restrict unique u a) v b
  have cleanG := unique_restrict (unique_restrict (HornPair.linear_unique linear) (name u) a) (name v) b
  have rawTrace : Probe.scan 0 ((f.restrict u a).restrict v b) = true :=
    conflict_implies_scan (p := (((f.restrict u a).restrict v b),vocabulary f)) cleanF flag
  have transferred := scan_transport separate twice cleanG rows₂ rawTrace
  rw [HornPair.scans_two_pins_false linear] at transferred
  contradiction

theorem raw_linear_no_learning {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3)
    (linear : HornPair.LinearThree (sourceCore f)) : learned (rawQuotient f) = [] := by
  have noDup : UniqueRows (rawQuotient f) := by
    intro r used
    obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
    exact List.nodup_dedup old
  have pairs : IncludedUnder (parent f) (rawQuotient f) (sourceCore f) := by
    intro r used
    obtain ⟨s,seen,signature⟩ := source_of_quotient_row three used
    exact ⟨s,seen,matches_literal signature⟩
  exact learned_empty_under_linear noDup linear (quotient_parent_injective three) pairs

theorem linear_source_recovers {f : CNF Nat} (shape : HornPair.LinearThree f) :
    sourceCore (normalize f) = f := by
  have noEmpty : f.any List.isEmpty ≠ true := by
    intro found
    obtain ⟨r,h,empty⟩ := List.any_eq_true.mp found
    have size := (shape.1 r h).1
    rw [List.isEmpty_iff.mp empty] at size
    contradiction
  have noPad : f.map pad = f := by
    calc
      f.map pad = f.map id := List.map_congr_left (fun r hr => by simp [pad,(shape.1 r hr).1])
      _ = f := List.map_id _
  rw [OccurrenceComponentCount.normalize,OccurrenceBarrier.Connected.paddedInput,
    OccurrenceBarrier.Connected.nonemptyInput,ite_eq_right noEmpty,List.map_cons,noPad]
  have front : pad OccurrenceBarrier.Connected.taut = OccurrenceBarrier.Connected.taut := rfl
  have skip : SignedPropagationSubstitution.tautology OccurrenceBarrier.Connected.taut = true := by decide
  rw [front,sourceCore,List.filter_cons,skip]
  change f.filter (fun r => !SignedPropagationSubstitution.tautology r) = f
  apply List.filter_eq_self.mpr
  intro r used
  have clean := (GridBarrier.source_row (shape.1 r used).1 (shape.1 r used).2).2
  have no : SignedPropagationSubstitution.tautology r = false := by
    apply Bool.eq_false_iff.mpr
    intro taut
    obtain ⟨l,hit,opp⟩ := List.any_eq_true.mp taut
    exact clean ⟨l,List.mem_toFinset.mpr hit,List.mem_toFinset.mpr (List.contains_iff_mem.mp opp)⟩
  simp [no]

theorem linear_quotient_shape {f : CNF Nat} (shape : HornPair.LinearThree f) :
    ∀ r ∈ rawQuotient (normalize f), r.length = 3 ∧ r.Nodup := by
  have three := OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  intro r used
  obtain ⟨src,fromSource,paired⟩ := source_of_quotient_row three used
  rw [linear_source_recovers shape] at fromSource
  have exactWidth := (quotient_row_card three used paired).trans
    (GridBarrier.source_row (shape.1 src fromSource).1 (shape.1 src fromSource).2).1
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp used
  exact ⟨exactWidth,List.nodup_dedup old⟩

theorem linear_stabilized_core {f : CNF Nat} (shape : HornPair.LinearThree f) (both : PureSweep.BothSigns f) :
    Stabilized.refineRows (table (image f)) = rawQuotient (normalize f) := by
  let src := normalize f
  let g := rawQuotient src
  have three : ∀ r ∈ src,r.length = 3 :=
    OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  have core : HornPair.LinearThree (sourceCore src) := (linear_source_recovers shape).symm ▸ shape
  have keepBoth : PureSweep.BothSigns (sourceCore src) := (linear_source_recovers shape).symm ▸ both
  have pure : PureSweep.prepare g = g := PureSweep.prepare_of_both (quotient_both three keepBoth)
  have single : narrow g = g := narrow_fixed_if_ternary
    (fun r used => ⟨(linear_quotient_shape shape r used).1.ge,(linear_quotient_shape shape r used).2⟩)
  have none : learned g = [] := raw_linear_no_learning three core
  have same : reduce g = g := reduce_of_no_learning none
  have stopped := stabilize_of_first_closed (show learned (reduce g) = [] by rw [same]; exact none)
  change stabilize (narrow (PureSweep.prepare g)) = g
  rw [pure,single,stopped,same]

theorem linear_stabilized_run {f : CNF Nat} (shape : HornPair.LinearThree f) (both : PureSweep.BothSigns f)
    (present : f ≠ []) : Stabilized.run (image f) = none := by
  let g := rawQuotient (normalize f)
  have three := OccurrenceComponentCount.normalize_three (fun r used => (shape.1 r used).1.le)
  obtain ⟨orig,used⟩ := List.exists_mem_of_ne_nil _ present
  have visible : orig ∈ sourceCore (normalize f) := (linear_source_recovers shape).symm ▸ used
  obtain ⟨r,used,signature⟩ := quotient_of_source_row three visible
  have nope : g.all (fun r => decide (r.length ≤ 2)) ≠ true := by
    intro checked
    have smaller := of_decide_eq_true (List.all_eq_true.mp checked r used)
    have width := (linear_quotient_shape shape r used).1
    omega
  have declined : decidePrepared g = none := by rw [decidePrepared,ite_eq_right nope]
  have skipped : Stabilized.attempt (image f) = none := by
    simp only [Stabilized.attempt,linear_stabilized_core shape both,show decidePrepared (rawQuotient (normalize f)) = none from declined,ite_self]
  have fallback : TightClosure.run (image f) = none :=
    OccurrenceComponentCount.image_fixed (fun r used => (shape.1 r used).1.le)
  simp [Stabilized.run,PureCleanup.resume,skipped,fallback]

theorem P_eq_NP_of_linear_remaining_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask encSignQuery encBool)
    (correct : ∀ q, Stabilized.run q = none → (ask q = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q)))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let decideFixed (f : CNF Nat) := if f.isEmpty then true else ask (image f)
  have empty : ComputableInPolyTime (fun f : CNF Nat => f.isEmpty) encCNF encBool :=
    (beq (length_list BatchBinary.encRow) (const 0)).of_enc_eq (fun f => by cases f <;> rfl)
  have program : ComputableInPolyTime decideFixed encCNF encBool :=
    empty.ite (const true) (runtime.comp OccurrenceComponentCount.image_poly)
  have restriction : ComputableInPolyTime (fun p : DenseLinearPadding.Fixed => decideFixed p.1)
      DenseLinearPadding.encFixed encBool := by
    obtain ⟨_,_,certificate⟩ := program.exists_degree
    exact (certificate.restrict _).computableInPolyTime
  apply DenseLinearPadding.P_eq_NP_of_fixed_solver _ restriction _ enc
  intro ⟨f,shape,_,both⟩
  change decideFixed f = true ↔ f.Satisfiable
  by_cases none : f = []
  · subst f
    exact ⟨fun _ => ⟨fun _ => false,rfl⟩,fun _ => rfl⟩
  · have alive : f.isEmpty ≠ true := fun empty => none (List.isEmpty_iff.mp empty)
    have allowed := correct _ (linear_stabilized_run shape both none)
    simpa only [decideFixed,ite_eq_right alive] using allowed.trans (OccurrenceComponentCount.image_exact f)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
