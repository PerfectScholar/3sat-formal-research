import ResidualUnitBankAdaptiveSharedGatePairPartNative

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1800000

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

theorem rounds_shape (f : CNF Nat) (k : Nat) : let g := step^[k] f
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
  rcases (rounds_shape f f.distinctVars.length).2 with eq | shape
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
      SymbolicBlock.storage_of_shape (rounds_shape f k).1 (rounds_shape f k).2)

def sharedReady (f : CNF Nat) : CNF Nat := SharedGate.prepare f.unitPropagate
def neutralReady (f : CNF Nat) : CNF Nat := sharedReady (NeutralPart.contract f)

def fromNeutral (f : CNF Nat) : Option Bool :=
  (leaf f).orElse fun _ => SharedGate.run (prepare f)

def fromShared (f : CNF Nat) : Option Bool :=
  (leaf f).orElse fun _ => fromNeutral (neutralReady f)

def run (f : CNF Nat) : Option Bool := fromShared (sharedReady f)

private theorem shared_ready_sat (f : CNF Nat) : (sharedReady f).Satisfiable ↔ f.Satisfiable :=
  (SharedGate.prepare_sat _).trans (CNF.satisfiable_unitPropagate_iff _)

private theorem neutral_ready_sat (f : CNF Nat) : (neutralReady f).Satisfiable ↔ f.Satisfiable :=
  (shared_ready_sat _).trans (NeutralPart.contract_sat _)

private theorem from_neutral_exact {f : CNF Nat} {b : Bool} (hit : fromNeutral f = some b) :
    b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ answer => leaf_exact answer)
    (fun _ answer => (SharedGate.run_exact answer).trans (prepare_sat _)) hit

private theorem from_shared_exact {f : CNF Nat} {b : Bool} (hit : fromShared f = some b) :
    b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ answer => leaf_exact answer)
    (fun _ answer => (from_neutral_exact answer).trans (neutral_ready_sat _)) hit

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  (from_shared_exact hit).trans (shared_ready_sat _)

theorem run_retains {f : CNF Nat} {b : Bool} (prior : NeutralPart.run f = some b) : run f = some b := by
  change (leaf (sharedReady f)).orElse (fun _ => leaf (neutralReady (sharedReady f))) = some b at prior
  cases first : leaf (sharedReady f) with
  | some a =>
    have eq : some a = some b := by simpa only [first,Option.orElse_some] using prior
    simpa only [run,fromShared,first,Option.orElse_some] using eq
  | none =>
    have eq : leaf (neutralReady (sharedReady f)) = some b := by simpa only [first,Option.orElse_none] using prior
    simp only [run,fromShared,first,Option.orElse_none,fromNeutral,eq,Option.orElse_some]

private theorem shared_ready_poly : ComputableInPolyTime sharedReady C C :=
  SharedGate.prepare_poly.comp Probe.unit_poly

private theorem neutral_ready_poly : ComputableInPolyTime neutralReady C C :=
  shared_ready_poly.comp NeutralPart.contract_poly

private theorem from_neutral_poly : ComputableInPolyTime fromNeutral C O :=
  BinaryTorsoPath.Mixed.orElse_poly leaf_poly (SharedGate.run_poly.comp prepare_poly)

private theorem from_shared_poly : ComputableInPolyTime fromShared C O :=
  BinaryTorsoPath.Mixed.orElse_poly leaf_poly (from_neutral_poly.comp neutral_ready_poly)

attribute [local irreducible] ComputableInPolyTime in
theorem run_poly : ComputableInPolyTime run C O := from_shared_poly.comp shared_ready_poly

theorem P_eq_NP_of_open_regions (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → pick f = none → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  apply SharedGate.P_eq_NP_of_no_packed_blocks (fun f => ask (prepare f)) (native.comp prepare_poly) _ enc
  intro f width _ _ _
  exact (correct _ (prepare_width width) (prepare_open width)).trans (prepare_sat f)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart
