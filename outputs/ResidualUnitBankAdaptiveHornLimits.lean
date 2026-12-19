import ResidualUnitBankAdaptiveHornNative

/-! Bounds for the search before short circuiting, and a general termination
depth whose dependence on the input is explicit. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive

open Cslib.Logic.PL
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces)

private theorem propagated_names (f : CNF Nat) : f.unitPropagate.numVars ≤ f.numVars :=
  Finset.card_le_card (f.vars_unitPropagate_subset.trans Finset.sdiff_subset)

theorem covered_of_name_bound {d : Nat} {f : CNF Nat} (bound : f.numVars ≤ d) : Covered d f := by
  induction d generalizing f with
  | zero =>
    left
    intro r hr
    by_contra! wide
    obtain ⟨l,inside⟩ := List.exists_mem_of_ne_nil r (by rintro rfl; simp at wide)
    have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,inside⟩)
    have pos : 0 < f.unitPropagate.distinctVars.length := List.length_pos_of_mem live
    rw [CNF.length_distinctVars] at pos
    have few := propagated_names f
    omega
  | succ d ih =>
    by_cases leaf : Leaf f.unitPropagate
    · exact Or.inl leaf
    · have wide : ¬ ∀ r ∈ f.unitPropagate,r.length ≤ 2 := fun short => leaf (Or.inl short)
      push Not at wide
      obtain ⟨r,used,large⟩ := wide
      obtain ⟨l,inside⟩ := List.exists_mem_of_ne_nil r (by rintro rfl; simp at large)
      have live := CNF.mem_vars.mpr ⟨r,used,l.2,inside⟩
      have reduced (bit : Bool) : (f.unitPropagate.restrict l.1 bit).numVars ≤ d :=
        Nat.lt_succ_iff.mp ((CNF.numVars_restrict_lt live).trans_le ((propagated_names f).trans bound))
      exact Or.inr ⟨l.1,CNF.mem_distinctVars.mpr live,ih (reduced false),ih (reduced true)⟩

theorem at_name_bound (f : CNF Nat) :
    ∃ b, check f.numVars f = some b ∧ (b = true ↔ f.Satisfiable) := by
  have enough := (check_covered f.numVars f).mpr (covered_of_name_bound le_rfl)
  cases h : check f.numVars f with
  | none => simp [h] at enough
  | some b => exact ⟨b,rfl,check_exact h⟩

/-- An upper count of calls to the leaf test obtained by charging every candidate
at each node, including candidates skipped after a decision is already found. -/
def inspections : Nat → CNF Nat → Nat
  | 0,_ => 1
  | d+1,f =>
    let g := f.unitPropagate
    1 + (g.distinctVars.map fun v =>
      inspections d (g.restrict v false) + inspections d (g.restrict v true)).sum

theorem inspections_bound (d : Nat) {n : Nat} {f : CNF Nat} (size : f.numVars ≤ n) :
    inspections d f ≤ (2*n+1)^d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    let g := f.unitPropagate
    let m := (2*n+1)^d
    let work (v : Nat) := inspections d (g.restrict v false) + inspections d (g.restrict v true)
    have live : g.numVars ≤ n := (propagated_names f).trans size
    have each (v : Nat) : work v ≤ m + m :=
      Nat.add_le_add (ih ((CNF.numVars_restrict_le ..).trans live))
        (ih ((CNF.numVars_restrict_le ..).trans live))
    have total := List.sum_le_length_nsmul (g.distinctVars.map work) (m+m) (by
      intro w used
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
      exact each v)
    have prep : (g.distinctVars.map work).sum ≤ n * (m+m) := by
      rw [List.length_map,CNF.length_distinctVars,nsmul_eq_mul] at total
      exact total.trans (Nat.mul_le_mul_right (m+m) live)
    have nonzero : 1 ≤ m := by
      have h : 0 < m := by dsimp [m]; positivity
      omega
    change 1 + (g.distinctVars.map work).sum ≤ (2*n+1)^(d+1)
    rw [pow_succ, ← show m = (2*n+1)^d by rfl]
    calc
      1 + (g.distinctVars.map work).sum ≤ 1 + n * (m+m) := Nat.add_le_add_left prep _
      _ ≤ m + n * (m+m) := Nat.add_le_add_right nonzero _
      _ = m * (2*n+1) := by ring

theorem component_inspections_bound (d : Nat) (f : CNF Nat) :
    ((pieces f).map fun p => inspections d p.2).sum ≤
      ((pieces f).map fun p => (2*p.2.numVars+1)^d).sum := by
  apply List.sum_le_sum
  intro p _
  exact inspections_bound d (f := p.2) le_rfl

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive
