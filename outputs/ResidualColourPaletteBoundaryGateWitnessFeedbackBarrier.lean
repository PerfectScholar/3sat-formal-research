import ResidualColourPaletteBoundaryGateWitnessBinaryFeedbackNative

/-! The conditional table only exposes the pin when its short rows allow
each other literal independently. Such support prevents either tier of
propagation from shrinking the common pool. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (build precedes vertices)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 8500
set_option maxHeartbeats 2550000

def pool (f : CNF Nat) (x : Lit) : Clause Nat :=
  (alphabet f).filter fun t => t != x.negate

def projected (f : CNF Nat) (x : Lit) : CNF Nat :=
  visible (pool f x,f)

def Free (f : CNF Nat) (x : Lit) : Prop :=
  ∀ t : Lit,t ≠ x.negate → ∃ a : Nat → Bool,
    a x.1 = x.2 ∧ a t.1 = t.2 ∧ (thinPart (projected f x)).eval a = true

def Unsupported (f : CNF Nat) (x : Lit) : Prop :=
  ∃ r ∈ projected f x,2 < r.length ∧ x ∉ r

def Taut (f : CNF Nat) : Prop := ∀ a : Nat → Bool,f.eval a = true

abbrev query (b f : CNF Nat) (x : Lit) : Query := (((b,build b),f),x)

private theorem self_not_negate (x : Lit) : x ≠ x.negate := by
  rcases x with ⟨v,b⟩
  cases b <;> simp [Std.Sat.Literal.negate]

private theorem negate_injective {t x : Lit} (h : t.negate = x.negate) : t = x := by
  rcases t with ⟨v,b⟩
  rcases x with ⟨w,c⟩
  cases b <;> cases c <;> simp_all [Std.Sat.Literal.negate]

private theorem pair_true {b : CNF Nat} (thin : Binary b) {a : Nat → Bool}
    (base : b.eval a = true) {t u : Lit} (one : a t.1 = t.2) (two : a u.1 = u.2) :
    conflict (build b,t,u) = false := by
  refine (pair_compatible thin t u).mpr ⟨a,base,fun l mem => ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact one
  · exact two

private theorem fits_model {b : CNF Nat} (thin : Binary b) {a : Nat → Bool}
    (base : b.eval a = true) {keep : Clause Nat}
    (each : ∀ l ∈ keep,a l.1 = l.2) {t : Lit} (on : a t.1 = t.2) :
    Exchange.fits ((build b,keep),t) = true :=
  Exchange.fits_exact.mpr ⟨pair_true thin base on on,fun l h =>
    ⟨pair_true thin base on (each l h),pair_true thin base (each l h) on⟩⟩

theorem seed_exact {b f : CNF Nat} {x : Lit} (thin : Binary b) (every : Taut b) (free : Free f x) :
    Pinned.seed ((build b,f),x) = pool f x := by
  unfold Pinned.seed pool
  apply List.filter_congr
  intro t _
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro pass
    have pair := ((Exchange.fits_exact.mp pass).2 x (List.mem_singleton_self _)).2
    obtain ⟨a,_,pins⟩ := (pair_compatible thin x t).mp pair
    have onX := pins x (by simp)
    have onT := pins t (by simp)
    apply bne_iff_ne.mpr
    rintro rfl
    exact (holds_negate a x).mp onT onX
  · intro other
    obtain ⟨a,onX,onT,_⟩ := free t (bne_iff_ne.mp other)
    exact fits_model thin (every a) (fun l hl => List.mem_singleton.mp hl ▸ onX) onT

private theorem slice_support {b f : CNF Nat} {x t : Lit} (every : Taut b) (free : Free f x)
    (distinct : t ≠ x.negate) :
    ∃ a : Nat → Bool,(slice (b,x,projected f x)).eval a = true ∧ a t.1 = t.2 := by
  obtain ⟨a,onX,onT,part⟩ := free t distinct
  exact ⟨a,by simp [slice,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,
      every a,onX,part],onT⟩

private theorem pinned_sweep_eq {b f : CNF Nat} {x : Lit}
    (thin : Binary b) (every : Taut b) (free : Free f x) :
    Pinned.sweep (build b,f) (pool f x) = pool f x := by
  simp only [Pinned.sweep]
  split
  · rfl
  · apply List.filter_eq_self.mpr
    intro t inPool
    have distinct := bne_iff_ne.mp (List.mem_filter.mp inPool).2
    obtain ⟨a,_,onT,part⟩ := free t distinct
    apply fits_model thin (every a) _ onT
    intro u seen
    have fromUnits := units_exact.mp seen
    have small : [u] ∈ thinPart (projected f x) :=
      List.mem_filter.mpr ⟨fromUnits,rfl⟩
    have holds := (CNF.eval_eq_true_iff ..).mp part _ small
    simpa [Clause.eval_cons,Literal.eval] using holds

private theorem conditional_sweep_eq {b f : CNF Nat} {x : Lit}
    (thin : Binary b) (every : Taut b) (free : Free f x) :
    ConditionalBinary.sweep (query b f x) (pool f x) = pool f x := by
  apply List.filter_eq_self.mpr
  intro t inPool
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro no
  have distinct := bne_iff_ne.mp (List.mem_filter.mp inPool).2
  obtain ⟨a,model,yes⟩ := slice_support every free distinct
  have edge := (GuardImplicationTable.precedes_exact (slice_binary thin) t t.negate).mp no
  exact (holds_negate a t).mp (beq_iff_eq.mp (edge a model (beq_iff_eq.mpr yes))) yes

theorem close_eq {b f : CNF Nat} {x : Lit} (thin : Binary b) (every : Taut b) (free : Free f x) :
    ConditionalBinary.close (query b f x) = pool f x := by
  have seed := seed_exact thin every free
  have old : Pinned.close ((build b,f),x) = pool f x := by
    unfold Pinned.close
    change ((Pinned.sweep (build b,f))^[Closure.alphabetCount f] (Pinned.seed ((build b,f),x))) = _
    rw [seed,Function.iterate_fixed (pinned_sweep_eq thin every free)]
  change ((ConditionalBinary.sweep (query b f x))^[Closure.alphabetCount f]
    (Pinned.close ((build b,f),x))) = pool f x
  rw [old,Function.iterate_fixed (conditional_sweep_eq thin every free)]

theorem finalRows_eq {b f : CNF Nat} {x : Lit} (thin : Binary b) (every : Taut b) (free : Free f x) :
    finalRows (query b f x) = projected f x := by
  simp only [finalRows,close_eq thin every free]
  rfl

theorem terminal_forces_only_pin {b f : CNF Nat} {x t : Lit}
    (thin : Binary b) (every : Taut b) (free : Free f x) :
    forced (query b f x) t = true ↔ t = x := by
  rw [forced,finalRows_eq thin every free]
  change precedes (build (slice (b,x,projected f x))) t.negate t = true ↔ t = x
  rw [GuardImplicationTable.precedes_exact (slice_binary thin)]
  constructor
  · intro claim
    by_contra unequal
    obtain ⟨a,model,onNeg⟩ := slice_support every free (fun eq => unequal (negate_injective eq))
    exact (holds_negate a t).mp onNeg (beq_iff_eq.mp (claim a model (beq_iff_eq.mpr onNeg)))
  · rintro rfl a model _
    exact beq_iff_eq.mpr (slice_elim model).2.1

theorem answer_none {b f : CNF Nat} {x : Lit} (thin : Binary b) (every : Taut b)
    (free : Free f x) (unsupported : Unsupported f x) : answer (query b f x) = none := by
  let q := query b f x
  have same := finalRows_eq thin every free
  obtain ⟨a,model,_⟩ := slice_support every free (self_not_negate x)
  have noConflict : (overlay q (finalRows q)).1 ≠ true := by
    rw [same]
    intro bad
    exact (conflict_exact thin).mp bad ⟨a,model⟩
  have notCovered : covered (overlay q (finalRows q),finalRows q) ≠ true := by
    intro verified
    obtain ⟨r,used,wide,missing⟩ := unsupported
    have mem : r ∈ finalRows q := same.symm ▸ used
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp verified _ mem) with short | supplied
    · have atMost : r.length ≤ 2 := of_decide_eq_true short
      omega
    · obtain ⟨t,there,h⟩ := List.any_eq_true.mp supplied
      have hit : forced q t = true := h
      exact missing ((terminal_forces_only_pin thin every free).mp hit ▸ there)
  rw [answer,ite_eq_right noConflict,ite_eq_right notCovered]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier
