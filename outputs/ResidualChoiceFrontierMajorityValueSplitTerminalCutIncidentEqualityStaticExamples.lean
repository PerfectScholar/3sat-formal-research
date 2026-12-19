import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityStaticExact

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static

open SignedSharing (Source)

theorem switched_derived : Derives Relay.switched.1 (.equal 0 5) := by
  have firstRule : Relay.Witness Relay.switched.1 0 0 1 :=
    ⟨2,Or.inl (by decide),Or.inl (by decide)⟩
  have secondRule : Relay.Witness Relay.switched.1 0 1 3 :=
    ⟨4,Or.inl (by decide),Or.inl (by decide)⟩
  have thirdRule : Relay.Witness Relay.switched.1 1 3 5 :=
    ⟨6,Or.inl (by decide),Or.inl (by decide)⟩
  have first := conditional_derived firstRule (.reflexive 0)
  have second := conditional_derived secondRule first
  have crossed := first.symmetric.transitive second
  exact first.transitive (conditional_derived thirdRule crossed)

theorem switched_core_pins_equal : (IncidentEquality.core Relay.switched).2.1 =
    (IncidentEquality.core Relay.switched).2.2 := by
  rw [← normalize_eq_core]
  exact (representative_exact ..).mpr switched_derived

private def controlValue (x : Nat) : Bool := x == 0 || x == 1 || x == 3 || x == 6

private theorem control_model : Source Relay.switchedControl.1 controlValue := by
  intro row used
  simp only [Relay.switchedControl,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem switched_control_not_derived : ¬ Derives Relay.switchedControl.1 (.equal 0 5) := by
  intro proof
  have falseEquality : true = false := proof.sound controlValue control_model
  exact Bool.noConfusion falseEquality

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static
