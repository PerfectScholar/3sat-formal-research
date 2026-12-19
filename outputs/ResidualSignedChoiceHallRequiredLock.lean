import ResidualSignedChoiceHallPairedDemand

/-! Two helpers saturate two reserved mandatory slots without any single forced allocation. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.RequiredLock

variable {I K : Type*} [DecidableEq K]

def locked (opts : I → Bool → Finset K) (h z : K) : (I ⊕ Bool) → Bool → Finset K :=
  Sum.elim opts (fun _ _ => {h,z})

theorem locked_exact {required : Finset K} {opts : I → Bool → Finset K} {h z : K}
    (different : h ≠ z) (outsideH : h ∉ required) (outsideZ : z ∉ required) :
    Feasible (insert h (insert z required)) (locked opts h z) ↔
      Feasible required (fun i b => opts i b \ ({h,z} : Finset K)) := by
  constructor
  · rintro ⟨sgn,pick,unique,allowed,covers⟩
    have first : pick (.inr false) ∈ ({h,z} : Finset K) := allowed (.inr false)
    have next : pick (.inr true) ∈ ({h,z} : Finset K) := allowed (.inr true)
    have separate : pick (.inr false) ≠ pick (.inr true) := fun same => Bool.noConfusion (Sum.inr.inj (unique same))
    have full (k : K) (inPair : k ∈ ({h,z} : Finset K)) : ∃ b, pick (.inr b) = k := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at first next inPair
      rcases first with lo | hi <;> rcases next with left | right
      · exact (separate (lo.trans left.symm)).elim
      · rcases inPair with rfl | rfl
        · exact ⟨false,lo⟩
        · exact ⟨true,right⟩
      · rcases inPair with rfl | rfl
        · exact ⟨true,left⟩
        · exact ⟨false,hi⟩
      · exact (separate (hi.trans right.symm)).elim
    refine ⟨fun i => sgn (.inl i),fun i => pick (.inl i),fun i j eq => Sum.inl.inj (unique eq),fun i => ?_,fun k need => ?_⟩
    · refine Finset.mem_sdiff.mpr ⟨allowed _,fun reserved => ?_⟩
      obtain ⟨b,used⟩ := full _ reserved
      exact Sum.inr_ne_inl (unique used)
    · have notReserved : k ∉ ({h,z} : Finset K) := by
        intro reported
        rcases Finset.mem_insert.mp reported with rfl | inTail
        · exact outsideH need
        · exact outsideZ (Finset.mem_singleton.mp inTail ▸ need)
      obtain ⟨j,hit⟩ := covers k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem need))
      cases j with
      | inl i => exact ⟨i,Finset.mem_sdiff.mpr ⟨hit,notReserved⟩⟩
      | inr b => exact (notReserved hit).elim
  · rintro ⟨sgn,pick,unique,allowed,covers⟩
    let extra (b : Bool) := if b then z else h
    let merged := Sum.elim pick extra
    have reserved (b : Bool) : extra b ∈ ({h,z} : Finset K) := by cases b <;> simp [extra]
    have extraInj : Function.Injective extra := by
      intro a b same
      cases a <;> cases b <;> simp_all [extra]
    refine ⟨Sum.elim sgn (fun _ => false),merged,?_,?_,?_⟩
    · intro i j eq
      cases i with
      | inl u =>
        cases j with
        | inl v => exact congrArg Sum.inl (unique eq)
        | inr v =>
          have same : extra v = pick u := eq.symm
          exact ((Finset.mem_sdiff.mp (allowed u)).2 (same ▸ reserved v)).elim
      | inr u =>
        cases j with
        | inl v =>
          have same : extra u = pick v := eq
          exact ((Finset.mem_sdiff.mp (allowed v)).2 (same ▸ reserved u)).elim
        | inr v => exact congrArg Sum.inr (extraInj eq)
    · rintro (i | b)
      · exact (Finset.mem_sdiff.mp (allowed i)).1
      · exact reserved b
    · intro k need
      rcases Finset.mem_insert.mp need with rfl | tail
      · exact ⟨.inr false,Finset.mem_insert_self _ _⟩
      · rcases Finset.mem_insert.mp tail with rfl | old
        · exact ⟨.inr true,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        · obtain ⟨i,hit⟩ := covers k old
          exact ⟨.inl i,(Finset.mem_sdiff.mp hit).1⟩

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.RequiredLock
