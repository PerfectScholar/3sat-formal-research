import ResidualColourPaletteBoundaryGateWitnessFeedbackBarrierClosure

/-! Projecting a signed linear ternary formula at one pivot leaves a
matching of binary rows. A ternary row away from the pivot is uncovered. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (vertices)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope

set_option maxRecDepth 8500
set_option maxHeartbeats 2800000

def SimpleThree (f : CNF Nat) : Prop :=
  ∀ r ∈ f,r.length = 3 ∧ (r.map Prod.fst).Nodup

def SignedLinear (f : CNF Nat) : Prop :=
  ∀ r ∈ f,∀ s ∈ f,r ≠ s →
    ∀ pivot ∈ r,pivot ∈ s →
      ∀ l ∈ r,∀ t ∈ s,l.1 ≠ pivot.1 → t.1 ≠ pivot.1 → l.1 ≠ t.1

def HasExteriorRow (f : CNF Nat) : Prop :=
  ∀ x ∈ vertices f,∃ r ∈ f,∀ l ∈ r,l.1 ≠ x.1

theorem narrow_eq_erase {f : CNF Nat} {r : Clause Nat} {x : Lit}
    (used : r ∈ f) (unique : r.Nodup) :
    narrowRow (pool f x,r) = r.erase x.negate := by
  have same : r.filter ((pool f x).contains) = r.filter (· != x.negate) := by
    apply List.filter_congr
    intro t ht
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,pool,List.mem_filter]
    have inAlpha : t ∈ alphabet f := alphabet_exact.mpr (List.mem_flatten.mpr ⟨r,used,ht⟩)
    exact and_iff_right inAlpha
  unfold narrowRow
  dsimp only
  rw [same, List.dedup_eq_self.mpr (List.filter_sublist.nodup unique),unique.erase_eq_filter]

private theorem binary_origin {f : CNF Nat} {x : Lit} {c : Clause Nat}
    (simple : SimpleThree f) (used : c ∈ thinPart (projected f x)) :
    ∃ r ∈ f,x.negate ∈ r ∧ c = r.erase x.negate := by
  have small := thinPart_binary (projected f x) c used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  have projectedEq := narrow_eq_erase (x := x) hr (List.Nodup.of_map Prod.fst (simple r hr).2)
  have present : x.negate ∈ r := by
    by_contra absent
    rw [projectedEq,List.erase_of_not_mem absent,(simple r hr).1] at small
    omega
  exact ⟨r,hr,present,projectedEq⟩

private theorem erase_avoids_name {r : Clause Nat} {x t : Lit}
    (unique : (r.map Prod.fst).Nodup) (pin : x.negate ∈ r) (live : t ∈ r.erase x.negate) :
    t.1 ≠ x.1 := by
  have noDup := List.Nodup.of_map Prod.fst unique
  rw [noDup.erase_eq_filter] at live
  obtain ⟨inRow,different⟩ := List.mem_filter.mp live
  intro name
  have eq := List.inj_on_of_nodup_map unique inRow pin name
  exact (bne_iff_ne.mp different) eq

theorem projected_short_matching {f : CNF Nat} {x : Lit}
    (simple : SimpleThree f) (linear : SignedLinear f) :
    x.1 ∉ (thinPart (projected f x)).vars ∧ MatchingBarrier.Matching (thinPart (projected f x)) := by
  constructor
  · intro occurs
    obtain ⟨c,used,b,lit⟩ := CNF.mem_vars.mp occurs
    obtain ⟨r,hr,pin,rfl⟩ := binary_origin simple used
    exact (erase_avoids_name (simple r hr).2 pin lit) rfl
  · constructor
    · intro c used
      obtain ⟨r,hr,pin,rfl⟩ := binary_origin simple used
      have size : (r.erase x.negate).length = 2 := by
        rw [List.length_erase_of_mem pin,(simple r hr).1]
      have nodup := ((List.erase_sublist (a := x.negate) (l := r)).map Prod.fst).nodup (simple r hr).2
      obtain ⟨l,t,eq⟩ := List.length_eq_two.mp size
      rw [eq] at nodup ⊢
      exact ⟨l,by simp,t,by simp,by simpa using nodup⟩
    · intro c hc d hd distinct l hl t ht
      obtain ⟨r,hr,rx,rfl⟩ := binary_origin simple hc
      obtain ⟨s,hs,sx,rfl⟩ := binary_origin simple hd
      have apart : r ≠ s := fun same => distinct (congrArg (fun (z : Clause Nat) => z.erase x.negate) same)
      exact linear r hr s hs apart x.negate rx sx l (List.erase_sublist.subset hl)
        t (List.erase_sublist.subset ht) (erase_avoids_name (x := x) (simple r hr).2 rx hl)
        (erase_avoids_name (x := x) (simple s hs).2 sx ht)

theorem signed_linear_shape {f : CNF Nat}
    (simple : SimpleThree f) (linear : SignedLinear f) (outside : HasExteriorRow f) : Shape f := by
  have thin : thinPart f = [] := List.eq_nil_iff_forall_not_mem.mpr (fun r used => by
    have small := thinPart_binary f r used
    have big := (simple r (List.mem_filter.mp used).1).1
    omega)
  apply shape_of_matching thin
  intro x hx
  obtain ⟨noPivot,matching⟩ := projected_short_matching (x := x) simple linear
  obtain ⟨r,used,away⟩ := outside x hx
  have notThere : x.negate ∉ r := fun h => (away _ h) rfl
  have noChange := (narrow_eq_erase (x := x) used (List.Nodup.of_map Prod.fst (simple r used).2)).trans
    (List.erase_of_not_mem notThere)
  have still : r ∈ projected f x :=
    List.mem_map.mpr ⟨r,used,noChange⟩
  exact ⟨noPivot,matching,r,still,by rw [(simple r used).1]; decide,fun h => away x h rfl⟩

theorem signed_linear_feedback_declines {f : CNF Nat}
    (simple : SimpleThree f) (linear : SignedLinear f) (outside : HasExteriorRow f) :
    Feedback.solve f = none :=
  feedback_declines (signed_linear_shape simple linear outside)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Barrier
