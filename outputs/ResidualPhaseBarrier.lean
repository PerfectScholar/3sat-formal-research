import ResidualPhaseProjection

/-! A pair of untouched shared names can force a shortened row that is
not covered by the original rows, while keeping every small cut closed. -/
namespace CanonicalResidual.Phase

open Cslib.Logic.PL Finset

def busRow (a b v : Nat) (s : Bool) : Row := {(a,true),(b,true),(v,s)}

def Broadcast (f : Key) (a b : Nat) : Prop :=
  a ≠ b ∧ a ∈ vars f ∧ b ∈ vars f ∧
    ∀ v ∈ vars f, v ≠ a → v ≠ b → ∀ s : Bool, busRow a b v s ∈ f

def SignedBroadcast (f : Key) (a b : Nat) (s : Bool) : Prop :=
  a ≠ b ∧ a ∈ vars f ∧ b ∈ vars f ∧
    ∀ v ∈ vars f, v ≠ a → v ≠ b → busRow a b v s ∈ f

theorem broadcast_signed {f : Key} {a b : Nat} (wire : Broadcast f a b) (s : Bool) :
    SignedBroadcast f a b s :=
  ⟨wire.1,wire.2.1,wire.2.2.1,fun v used left right => wire.2.2.2 v used left right s⟩

private theorem restrict_keeps {f : Key} {plan : Row} {row : Row}
    (old : row ∈ f) (away : ∀ l ∈ row, l.1 ∉ Obligation.names plan) :
    row ∈ restrictPlan f plan := by
  apply mem_restrictPlan.mpr
  refine ⟨row,old,Finset.disjoint_left.mpr ?_,Finset.filter_true_of_mem away⟩
  intro l hr hp
  exact away l hr (Obligation.mem_names.mpr ⟨l.2,hp⟩)

private theorem broadcast_kept {f : Key} {plan : Row} {a b : Nat} {s : Bool}
    (wire : SignedBroadcast f a b s) (left : a ∉ Obligation.names plan)
    (right : b ∉ Obligation.names plan)
    {v : Nat} (used : v ∈ vars f \ Obligation.names plan) (va : v ≠ a) (vb : v ≠ b) :
    busRow a b v s ∈ restrictPlan f plan := by
  apply restrict_keeps (wire.2.2.2 v (Finset.mem_sdiff.mp used).1 va vb)
  intro l present
  simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at present
  rcases present with rfl | rfl | rfl
  · exact left
  · exact right
  · exact (Finset.mem_sdiff.mp used).2

private theorem third_name {S : Finset Nat} {a b : Nat} (large : 2 < S.card) :
    ∃ w ∈ S, w ≠ a ∧ w ≠ b := by
  classical
  by_contra absent
  have included : S ⊆ ({a,b} : Finset Nat) := by
    intro x hx
    by_cases h : x = a
    · simp [h]
    · by_cases j : x = b
      · simp [j]
      · exact (absent ⟨x,hx,h,j⟩).elim
  have bound := Finset.card_le_card included
  have size : ({a,b} : Finset Nat).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  omega

private theorem pair_vars {f : Key} {plan : Row} {a b : Nat} {s : Bool}
    (wire : SignedBroadcast f a b s) (left : a ∉ Obligation.names plan) (right : b ∉ Obligation.names plan)
    (large : 2 < (vars f \ Obligation.names plan).card) :
    vars (restrictPlan f plan) = vars f \ Obligation.names plan := by
  apply Finset.Subset.antisymm (vars_restrictPlan f plan)
  intro v used
  obtain ⟨w,hw,wa,wb⟩ := third_name (a := a) (b := b) large
  have witness := broadcast_kept wire left right hw wa wb
  by_cases va : v = a
  · subst v
    exact mem_vars.mpr ⟨_,witness,true,by simp [busRow]⟩
  by_cases vb : v = b
  · subst v
    exact mem_vars.mpr ⟨_,witness,true,by simp [busRow]⟩
  exact mem_vars.mpr ⟨_,broadcast_kept wire left right used va vb,s,by simp [busRow]⟩

private theorem survives_single_cut {a b : Nat} {fence : Finset Nat}
    (ne : a ≠ b) (small : fence.card ≤ 1) : a ∉ fence ∨ b ∉ fence := by
  by_cases ha : a ∈ fence
  · right
    intro hb
    have count := Finset.card_le_card (show ({a,b} : Finset Nat) ⊆ fence from
      Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
    simp [ne] at count
    omega
  · exact Or.inl ha

theorem intact_signed_blocks_cut {f : Key} {plan : Row} {a b cap : Nat} {s : Bool}
    (wire : SignedBroadcast f a b s) (left : a ∉ Obligation.names plan) (right : b ∉ Obligation.names plan)
    (large : max 2 (cap+1) < (vars f \ Obligation.names plan).card)
    {fence inside : Finset Nat} (one : fence.card ≤ 1) :
    Separator.cutCheck cap (restrictPlan f plan) fence inside = false := by
  let S := vars f \ Obligation.names plan
  let g := restrictPlan f plan
  have big : 2 < S.card := (le_max_left _ _).trans_lt large
  have vg : vars g = S := pair_vars wire left right big
  obtain ⟨w,hw,wa,wb⟩ := third_name (a := a) (b := b) big
  have connecting := broadcast_kept wire left right hw wa wb
  by_contra h
  change ¬ Separator.cutCheck cap g fence inside = false at h
  have passes : Separator.cutCheck cap g fence inside = true := by
    cases eq : Separator.cutCheck cap g fence inside <;> simp_all
  obtain ⟨⟨x,hx⟩,sub,_,limit,closed,_⟩ := Separator.cutCheck_iff.mp passes
  have xS : x ∈ S := vg ▸ sub hx
  obtain ⟨hub, hubPair, hubOutside⟩ : ∃ u, (u = a ∨ u = b) ∧ u ∉ fence := by
    rcases survives_single_cut wire.1 one with h | h
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨b,Or.inr rfl,h⟩
  have hubLit (v : Nat) : (hub,true) ∈ busRow a b v s := by
    rcases hubPair with rfl | rfl <;> simp [busRow]
  have insideHub : hub ∈ inside := by
    by_cases hxA : x = a
    · subst x
      exact Separator.extend_inside closed connecting (p := (a,true)) (by simp [busRow]) (hubLit w)
        hx hubOutside
    by_cases hxB : x = b
    · subst x
      exact Separator.extend_inside closed connecting (p := (b,true)) (by simp [busRow]) (hubLit w)
        hx hubOutside
    exact Separator.extend_inside closed (broadcast_kept wire left right xS hxA hxB)
      (p := (x,s)) (by simp [busRow]) (hubLit x) hx hubOutside
  have covered : S ⊆ inside ∪ fence := by
    intro v used
    by_cases onFence : v ∈ fence
    · exact Finset.mem_union_right _ onFence
    apply Finset.mem_union_left _
    by_cases va : v = a
    · subst v
      exact Separator.extend_inside closed connecting (hubLit w) (q := (a,true))
        (by simp [busRow]) insideHub onFence
    by_cases vb : v = b
    · subst v
      exact Separator.extend_inside closed connecting (hubLit w) (q := (b,true))
        (by simp [busRow]) insideHub onFence
    exact Separator.extend_inside closed (broadcast_kept wire left right used va vb)
      (hubLit v) (q := (v,s)) (by simp [busRow]) insideHub onFence
  have bound := (Finset.card_le_card covered).trans (Finset.card_union_le inside fence)
  have strict : cap+1 < S.card := (le_max_right _ _).trans_lt large
  omega

theorem intact_signed_blocks_cuts {f : Key} {plan : Row} {a b cap : Nat} {s : Bool}
    (wire : SignedBroadcast f a b s) (left : a ∉ Obligation.names plan) (right : b ∉ Obligation.names plan)
    (large : max 2 (cap+1) < (vars f \ Obligation.names plan).card) :
    Separator.compact cap (restrictPlan f plan) = restrictPlan f plan :=
  Separator.compact_no_cuts (fun _ _ one => intact_signed_blocks_cut wire left right large one)

theorem intact_broadcast_blocks_cuts {f : Key} {plan : Row} {a b cap : Nat}
    (wire : Broadcast f a b) (left : a ∉ Obligation.names plan) (right : b ∉ Obligation.names plan)
    (large : max 2 (cap+1) < (vars f \ Obligation.names plan).card) :
    Separator.compact cap (restrictPlan f plan) = restrictPlan f plan :=
  intact_signed_blocks_cuts (broadcast_signed wire true) left right large

theorem intact_signed_blocks_phase {f : Key} {plan : Row} {a b cap v : Nat} {s : Bool}
    (wire : SignedBroadcast f a b (!s)) (left : a ∉ Obligation.names plan) (right : b ∉ Obligation.names plan)
    (large : max 2 (cap+1) < (vars f \ Obligation.names plan).card)
    (marked : (v,s) ∈ plan) (active : v ∈ vars f)
    (noCover : ∀ row ∈ f, ¬ row ⊆ ({(a,true),(b,true)} : Row)) :
    check cap f plan = none := by
  by_cases inconsistent : Tautological plan
  · simp [check,inconsistent]
  have project : candidate cap f plan = restrictPlan f plan :=
    intact_signed_blocks_cuts wire left right large
  have assigned : v ∈ Obligation.names plan := Obligation.mem_names.mpr ⟨s,marked⟩
  have va : v ≠ a := fun same => left (same ▸ assigned)
  have vb : v ≠ b := fun same => right (same ▸ assigned)
  have blocked : (v,!s) ∉ plan := fun other => inconsistent ⟨(v,s),marked,other⟩
  have conflict : busRow a b v (!s) ∈ f := wire.2.2.2 v active va vb
  have remainder : ({(a,true),(b,true)} : Row) ∈ restrictPlan f plan := by
    apply mem_restrictPlan.mpr
    refine ⟨busRow a b v (!s),conflict,Finset.disjoint_left.mpr ?_,?_⟩
    · intro l inRow mark
      simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at inRow
      rcases inRow with rfl | rfl | rfl
      · exact left (Obligation.mem_names.mpr ⟨true,mark⟩)
      · exact right (Obligation.mem_names.mpr ⟨true,mark⟩)
      · exact blocked mark
    · simp [busRow,Finset.filter_insert,Finset.filter_singleton,left,right,assigned]
  have no : ¬ Covers (candidate cap f plan) f := by
    rw [project]
    intro covered
    obtain ⟨r,hr,entails⟩ := covered _ remainder
    exact noCover r hr entails
  simp [check,no]

theorem intact_broadcast_blocks_phase {f : Key} {plan : Row} {a b cap : Nat}
    (wire : Broadcast f a b) (left : a ∉ Obligation.names plan) (right : b ∉ Obligation.names plan)
    (large : max 2 (cap+1) < (vars f \ Obligation.names plan).card)
    (picked : plan.Nonempty) (active : Obligation.names plan ⊆ vars f)
    (noCover : ∀ row ∈ f, ¬ row ⊆ ({(a,true),(b,true)} : Row)) :
    check cap f plan = none := by
  obtain ⟨⟨v,s⟩,marked⟩ := picked
  exact intact_signed_blocks_phase (broadcast_signed wire (!s)) left right large marked
    (active (Obligation.mem_names.mpr ⟨s,marked⟩)) noCover

end CanonicalResidual.Phase

#print axioms CanonicalResidual.Phase.intact_broadcast_blocks_cuts
#print axioms CanonicalResidual.Phase.intact_broadcast_blocks_phase
#print axioms CanonicalResidual.Phase.intact_signed_blocks_phase
