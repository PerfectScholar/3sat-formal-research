import ResidualScopeAffineFeedbackBarrier

/-! Constraints with at most one free variable have exact unary semantics. -/
namespace CanonicalResidual.NAE

def Rigid (s e : Finset Nat) : Prop := (e \ s).card ≤ 1

private theorem transfer_with_one_free {s e : Finset Nat} {a b : Nat → Bool} {v : Nat}
    (edge : e \ s = {v}) (same : Agrees s a b) :
    Agrees e b (Function.update a v (b v)) := by
  intro x hx
  by_cases on : x = v
  · subst x
    exact Function.update_self _ _ _
  · have fixed : x ∈ s := by
      by_contra off
      exact on (Finset.mem_singleton.mp (edge ▸ Finset.mem_sdiff.mpr ⟨hx,off⟩))
    exact (Function.update_of_ne on _ _).trans (same x fixed).symm

/-- Simultaneous unary constraints on Boolean coordinates follow from two-edge support. -/
theorem rigid_extension_of_two {es : Hypergraph} (s : Finset Nat) (a : Nat → Bool)
    (local_ : ∀ patch ⊆ es, patch.card ≤ 2 →
      ∃ b, Agrees s a b ∧ Coloring patch b) :
    ∃ b, Agrees s a b ∧ ∀ e ∈ es, Rigid s e → Mixed e b := by
  classical
  have perVar (v : Nat) : ∃ c : Bool, ∀ e ∈ es, e \ s = {v} → Mixed e (Function.update a v c) := by
    by_cases all : ∀ e ∈ es, e \ s = {v} → Mixed e (Function.update a v false)
    · exact ⟨false,all⟩
    · push Not at all
      obtain ⟨first,hfirst,firstOne,miss⟩ := all
      refine ⟨true,fun e he one => ?_⟩
      obtain ⟨b,same,good⟩ := local_ {first,e} (by simp [Finset.insert_subset_iff,hfirst,he])
        (DistinctSupports.card_pair first e)
      have firstOk := mixed_transfer (good first (by simp)) (transfer_with_one_free firstOne same)
      have high : b v = true := by
        cases bit : b v
        · exact (miss (by simpa only [bit] using firstOk)).elim
        · rfl
      simpa only [high] using mixed_transfer (good e (by simp)) (transfer_with_one_free one same)
  choose col ok using perVar
  let b (v : Nat) := if v ∈ s then a v else col v
  refine ⟨b,fun v hv => by simp [b,hv],fun e he few => ?_⟩
  by_cases zero : e \ s = ∅
  · obtain ⟨c,kept,good⟩ := local_ {e} (Finset.singleton_subset_iff.mpr he) (by simp)
    apply mixed_transfer (good e (by simp))
    intro v hv
    have same : v ∈ s := Finset.sdiff_eq_empty_iff_subset.mp zero hv
    simpa only [b,ite_eq_left same] using (kept v same).symm
  · have cardOne : (e \ s).card = 1 := by
      have possible := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr zero)
      unfold Rigid at few
      omega
    obtain ⟨v,shape⟩ := Finset.card_eq_one.mp cardOne
    have outside : v ∉ s := (Finset.mem_sdiff.mp (shape.symm ▸ Finset.mem_singleton_self v)).2
    apply mixed_transfer (ok v e he shape)
    intro x hx
    by_cases atOne : x = v
    · subst x
      simp [b,outside]
    · have fixed : x ∈ s := by
        by_contra off
        exact atOne (Finset.mem_singleton.mp (shape ▸ Finset.mem_sdiff.mpr ⟨hx,off⟩))
      simp [b,fixed,Function.update_of_ne atOne]

theorem expanded_rigid_extension {es base : Hypergraph} (uniform : ThreeUniform es)
    (expands : LargeUnions es 4) (included : base ⊆ es) (small : base.card ≤ 2)
    {a : Nat → Bool} (color : Coloring base a) :
    ∃ b, Agrees (base.biUnion id) a b ∧
      ∀ e ∈ es, Rigid (base.biUnion id) e → Mixed e b :=
  rigid_extension_of_two _ a (fun _ hpatch few =>
    ScopeAffineFeedback.extend_two_blocks uniform expands included hpatch small few color)

end CanonicalResidual.NAE
