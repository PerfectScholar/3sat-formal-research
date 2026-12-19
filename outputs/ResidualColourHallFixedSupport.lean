import ResidualColourHallDegree
import ResidualColourHallSolve

namespace CanonicalResidual.ColourApexFold.ColourDomain.HallPeel

def FlexibleCore (q : State) (xs : List Nat) : Prop :=
  DegreeCore q.1 xs ∧
  (∀ v ∈ xs,adjacent q.1 v v = false) ∧
  ∀ v ∈ xs,∀ c : Fin 3,∃ f,Fits q f ∧ f v = c

theorem flexible_core_survives {q : State} {xs : List Nat} (flex : FlexibleCore q xs) :
    xs ⊆ survivors q := by
  apply (survivors_greatest q).2
  refine ⟨flex.1.1,fun v hv => ?_⟩
  have full : Full (induce q.1 xs,q.2) := by
    intro u hu c low
    obtain ⟨f,fit,paint⟩ := flex.2.2 u hu ⟨c,low⟩
    have has := fit.2 u (flex.1.1 hu)
    simpa only [paint] using has
  have big := flex.1.2 v hv
  apply Bool.eq_false_iff.mpr
  intro remov
  exact Nat.not_lt_of_ge big ((full_iff_low_degree full hv).mp remov).2

theorem flexible_core_after_shrink {q : State} {xs : List Nat} (flex : FlexibleCore q xs) :
    FlexibleCore (shrink q) xs := by
  have alive := flexible_core_survives flex
  refine ⟨⟨alive,fun v hv => ?_⟩,fun v hv => ?_,fun v hv c => ?_⟩
  · change 3 ≤ (neighbourhood (induce (induce q.1 (survivors q)) xs) v).length
    rw [OnePortPeel.induce_twice alive]
    exact flex.1.2 v hv
  · exact (induced_adjacent (g := q.1) (alive hv) (alive hv)).trans (flex.2.1 v hv)
  · obtain ⟨f,fit,val⟩ := flex.2.2 v hv c
    have remains : Fits (reduce q) f := (survivors_projection q f).mpr ⟨f,fit,fun _ _ => rfl⟩
    exact ⟨f,(trim_exact (reduce q) f).mpr remains,val⟩

theorem flexible_core_after_exact_table {q : State} {xs : List Nat} {t : Table}
    (exactFits : ∀ f,Fits (q.1,t) f ↔ Fits q f) (flex : FlexibleCore q xs) :
    FlexibleCore (q.1,t) xs := by
  refine ⟨flex.1,flex.2.1,fun v hv c => ?_⟩
  obtain ⟨f,fit,val⟩ := flex.2.2 v hv c
  exact ⟨f,(exactFits f).mpr fit,val⟩

theorem inspect_misses_flexible_core {q : State} {xs : List Nat}
    (nonempty : xs ≠ []) (flex : FlexibleCore q xs) : inspect q = none := by
  obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  have live := flex.1.1 used
  have available : (colours q.2 v) = palette := by
    apply List.filter_eq_self.mpr
    intro c listed
    have low := submenu_range (cs := palette) (by decide) listed
    obtain ⟨f,fit,val⟩ := flex.2.2 v used ⟨c,low⟩
    apply List.contains_iff_mem.mpr
    have has := fit.2 v live
    simpa only [val] using has
  have short : (narrow q).length < q.1.1.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨v,live,by simp [available,palette]⟩
  have notAll : ((narrow q).length == q.1.1.length) = false :=
    Bool.eq_false_iff.mpr (fun h => (Nat.ne_of_lt short) (beq_iff_eq.mp h))
  have notFalse : inspect q ≠ some false := by
    rintro no
    obtain ⟨f,proper,_⟩ := flex.2.2 v used 0
    exact inspect_rejects no ⟨f,proper⟩
  have notTrue : inspect q ≠ some true := by
    change (if emptyDomain q then some false else if BinaryMenus.solve (binary q)
      then if (narrow q).length == q.1.1.length then some true else none else some false) ≠ some true
    cases emptyDomain q <;> cases BinaryMenus.solve (binary q) <;> simp [notAll]
  cases verdict : inspect q with
  | none => rfl
  | some b => cases b
              · exact (notFalse verdict).elim
              · exact (notTrue verdict).elim

theorem after_probes_misses_flexible_core {q : State} {xs : List Nat}
    (nonempty : xs ≠ []) (flex : FlexibleCore q xs) : afterProbes q = none :=
  inspect_misses_flexible_core nonempty
    (flexible_core_after_shrink (flexible_core_after_exact_table (close_probes_exact q) flex))

theorem trial_misses_flexible_core {q : State} {xs : List Nat}
    (nonempty : xs ≠ []) (flex : FlexibleCore q xs) : trial q = none :=
  after_probes_misses_flexible_core nonempty
    (flexible_core_after_shrink (flexible_core_after_exact_table (forced_exact q) flex))

end CanonicalResidual.ColourApexFold.ColourDomain.HallPeel
