import AffineConditionalSyndromeSharedCutAnswer

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

theorem withInterface_yes {k : Nat} {q : Cut} {hint : Interface}
    (pass : validate q hint = true) (fits : hint.2.length ≤ k)
    {h : Bits} (seen : h ∈ enumerate q.1.length k hint.2) (yes : answer q hint h = some true) :
    withInterface k q hint = some true := by
  have available : some true ∈ (enumerate q.1.length k hint.2).map (answer q hint) :=
    List.mem_map.mpr ⟨h,seen,yes⟩
  simp [withInterface,anyReply,pass,fits,available]

theorem withInterface_no {k : Nat} {q : Cut} {hint : Interface}
    (pass : validate q hint = true) (fits : hint.2.length ≤ k)
    (no : ∀ h ∈ enumerate q.1.length k hint.2,answer q hint h = some false) :
    withInterface k q hint = some false := by
  have all {v : Option Bool} (hv : v ∈ (enumerate q.1.length k hint.2).map (answer q hint)) :
      v = some false := by
    obtain ⟨h,seen,rfl⟩ := List.mem_map.mp hv
    exact no h seen
  have noTrue : some true ∉ (enumerate q.1.length k hint.2).map (answer q hint) := by
    intro h
    have wrong := Option.some.inj (all h)
    cases wrong
  have noPending : none ∉ (enumerate q.1.length k hint.2).map (answer q hint) := by
    intro h
    have wrong := all h
    cases wrong
  simp [withInterface,anyReply,pass,fits,noTrue,noPending]

theorem positions_length (q : Instance) : (positions q).length = q.2.length-1 := by
  simp [positions]

/-- Searching the prefix cuts preserves a decision made by any nontrivial prefix cut. -/
theorem scan_retains_cut {k : Nat} {q : Instance} {i : Nat} {v : Bool}
    (inside : i ∈ positions q) (given : attempt k (cutAt q i) = some v) :
    scan k q = some v := by
  cases h : firstCut k q with
  | none =>
    have unseen := List.find?_eq_none.mp h i inside
    simp [given] at unseen
  | some j =>
    have selected : (attempt k (cutAt q j)).isSome = true :=
      List.find?_some (p := fun i => (attempt k (cutAt q i)).isSome) h
    cases got : attempt k (cutAt q j) with
    | none => simp [got] at selected
    | some b =>
      have yes : b = true ↔ RePair.HasSum q := (attempt_sound got).trans (cutAt_exact q j)
      have other : v = true ↔ RePair.HasSum q := (attempt_sound given).trans (cutAt_exact q i)
      have same : b = v := Bool.eq_iff_iff.mpr (yes.trans other.symm)
      simp [scan,h,got,same]

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

