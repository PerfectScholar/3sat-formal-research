import ResidualSeedAutarkyCompactRailAlias

namespace CanonicalResidual.SeedAutarky.Compact.SingleRail

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open RailAlias (Moves readBinary equalRails equal_exact reduced reduced_eval)

set_option maxRecDepth 15000
set_option maxHeartbeats 4200000

def representative (o : Oracle) (names : List Nat) (v : Nat) : Nat :=
  (names.find? (equalRails o v)).getD v

def moves (g : CNF Nat) : Moves :=
  let names := g.distinctVars
  let oracle := readBinary g
  names.map fun v => (v,representative oracle names v)

private theorem representative_agrees (g : CNF Nat) (names : List Nat) (v : Nat)
    {a : Nat → Bool} (model : (ImplicationCover.base g).eval a = true) :
    a (representative (readBinary g) names v) = a v := by
  unfold representative
  cases choose : names.find? (equalRails (readBinary g) v) with
  | none => rfl
  | some w => exact ((equal_exact g v w).mp (List.find?_some (p := equalRails (readBinary g) v) choose) a model).symm

theorem rename_present {g : CNF Nat} {v : Nat} (seen : v ∈ g.distinctVars) :
    RailAlias.rename (moves g) v = representative (readBinary g) g.distinctVars v := by
  let rep := representative (readBinary g) g.distinctVars
  have row : (v,rep v) ∈ moves g := List.mem_map_of_mem seen
  unfold RailAlias.rename
  cases h : (moves g).find? (fun p => p.1 == v) with
  | none => exact ((List.find?_eq_none.mp h _ row) (beq_iff_eq.mpr rfl)).elim
  | some pair =>
    have key : pair.1 = v := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat => p.1 == v) h)
    obtain ⟨u,_,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    subst pair
    simp only at key
    subst u
    rfl

theorem rename_absent {g : CNF Nat} {v : Nat} (outside : v ∉ g.distinctVars) :
    RailAlias.rename (moves g) v = v := by
  unfold RailAlias.rename
  cases h : (moves g).find? (fun p => p.1 == v) with
  | none => rfl
  | some pair =>
    have key : pair.1 = v := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat => p.1 == v) h)
    obtain ⟨u,seen,eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    subst pair
    exact (outside (key ▸ seen)).elim

/-- The table identifies exactly the values forced equal by the binary part on the live names. -/
theorem same_image_iff {g : CNF Nat} {u v : Nat} (left : u ∈ g.distinctVars) (right : v ∈ g.distinctVars) :
    RailAlias.rename (moves g) u = RailAlias.rename (moves g) v ↔ equalRails (readBinary g) u v = true := by
  rw [rename_present left,rename_present right,equal_exact]
  constructor
  · intro same a model
    rw [← representative_agrees g g.distinctVars u model,← representative_agrees g g.distinctVars v model,same]
  · intro same
    have tests : equalRails (readBinary g) u = equalRails (readBinary g) v := by
      funext w
      apply Bool.eq_iff_iff.mpr
      rw [equal_exact,equal_exact]
      exact ⟨fun h a m => (same a m).symm.trans (h a m),fun h a m => (same a m).trans (h a m)⟩
    change (g.distinctVars.find? (equalRails (readBinary g) u)).getD u =
      (g.distinctVars.find? (equalRails (readBinary g) v)).getD v
    rw [← tests]
    cases h : g.distinctVars.find? (equalRails (readBinary g) u) with
    | none => exact ((List.find?_eq_none.mp h u left) ((equal_exact g u u).mpr (fun _ _ => rfl))).elim
    | some w => rfl

theorem lift_fixes (g : CNF Nat) {a : Nat → Bool} (model : g.eval a = true) :
    a ∘ RailAlias.rename (moves g) = a := by
  have small : (ImplicationCover.base g).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  funext v
  change a (RailAlias.rename (moves g) v) = a v
  by_cases seen : v ∈ g.distinctVars
  · rw [rename_present seen]
    exact representative_agrees g g.distinctVars v small
  · rw [rename_absent seen]

/-- Quotient models and original models admit exactly the same joint observations after lifting. -/
theorem model_observation_iff (g : CNF Nat) (observe : (Nat → Bool) → Prop) :
    (∃ a : Nat → Bool,(reduced g (moves g)).eval a = true ∧ observe (a ∘ RailAlias.rename (moves g))) ↔
      ∃ a : Nat → Bool,g.eval a = true ∧ observe a := by
  constructor
  · rintro ⟨a,model,pass⟩
    exact ⟨a ∘ RailAlias.rename (moves g),(reduced_eval g (moves g) a).symm.trans model,pass⟩
  · rintro ⟨a,model,pass⟩
    refine ⟨a,?_ ,?_⟩
    · rw [reduced_eval,lift_fixes g model]
      exact model
    · rwa [lift_fixes g model]

#print axioms rename_present
#print axioms rename_absent
#print axioms same_image_iff
#print axioms lift_fixes
#print axioms model_observation_iff

end CanonicalResidual.SeedAutarky.Compact.SingleRail
