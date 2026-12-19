import ResidualUnitBankAdaptiveSharedGateRelaxationClosureNative

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 650000

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

def prepare (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have each (n : Nat) (f : CNF Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (step_sat f)
  exact each _ f

theorem elimination_rounds_shape (f : CNF Nat) (k : Nat) : let g := step^[k] f
    g.distinctVars ⊆ f.distinctVars ∧ (g = f ∨ (g.Nodup ∧ ∀ r ∈ g,r.length ≤ 3)) := by
  induction k with
  | zero => exact ⟨fun _ h => h,Or.inl rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let g := step^[k] f
    have names : g.distinctVars ⊆ f.distinctVars := ih.1
    refine ⟨fun _ v => names (step_names g v),?_⟩
    rcases step_shape g with eq | shape
    · rw [eq]; exact ih.2
    · exact Or.inr shape

theorem prepare_width {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ prepare f,r.length ≤ 3 := by
  rcases (elimination_rounds_shape f f.distinctVars.length).2 with eq | shape
  · simpa only [prepare,eq] using small
  · exact shape.2

theorem prepare_fixed (f : CNF Nat) : step (prepare f) = prepare f := by
  have enough (n : Nat) (f : CNF Nat) (bound : f.numVars ≤ n) : step (step^[n] f) = step^[n] f := by
    induction n generalizing f with
    | zero =>
      change step f = f
      by_contra different
      have drop := step_decreases different
      omega
    | succ n ih =>
      by_cases stopped : step f = f
      · rw [Function.iterate_fixed stopped,stopped]
      · have drop := step_decreases stopped
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact enough _ f (by simp [CNF.length_distinctVars])

theorem prepare_open {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) : pick (prepare f) = none :=
  (step_fixed_iff (prepare_width small)).mp (prepare_fixed f)

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  iterate ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)) id' step_poly
    SymbolicBlock.storage_poly (fun f k _ =>
      SymbolicBlock.storage_of_shape (elimination_rounds_shape f k).1 (elimination_rounds_shape f k).2)

def run (f : CNF Nat) : Option Bool := (BinaryRelaxation.run f).orElse fun _ => BinaryRelaxation.run (prepare f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ answer => BinaryRelaxation.run_exact answer)
    (fun _ answer => (BinaryRelaxation.run_exact answer).trans (prepare_sat _)) hit

theorem run_retains {f : CNF Nat} {b : Bool} (hit : BinaryRelaxation.run f = some b) : run f = some b := by
  simp [run,hit]

attribute [local irreducible] ComputableInPolyTime in
theorem run_poly : ComputableInPolyTime run C O := by
  have finish : ComputableInPolyTime (BinaryRelaxation.run ∘ prepare) C O := BinaryRelaxation.run_poly.comp prepare_poly
  exact BinaryTorsoPath.Mixed.orElse_poly BinaryRelaxation.run_poly finish

theorem P_eq_NP_of_relaxation_closure_residuals (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → pick f = none → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply BinaryRelaxation.P_eq_NP_of_binary_relaxation_residuals (fun f => ask (prepare f)) (native.comp prepare_poly) _ enc
  intro f width _
  exact (correct _ (prepare_width width) (prepare_open width)).trans (prepare_sat f)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure
