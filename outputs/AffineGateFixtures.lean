import AffineRelaxationExact

/-! Four overlapping rows reveal a hidden complement; a distinct-support CNF is invisible. -/
namespace AffineGateFixtures

open Cslib.Logic.PL AffineGateRows BinaryRowRemainder
open AffinePivotDefect (F₂)
open BooleanWitnessCircuitCNF (asBit)
open SignedPropagationSubstitution (rewrite)
open scoped BigOperators

def gates (i : Fin 4) : Gate 7 :=
  match i.val with
  | 0 => ⟨0, 1, 2, false⟩
  | 1 => ⟨1, 3, 4, false⟩
  | 2 => ⟨2, 3, 5, false⟩
  | _ => ⟨4, 5, 6, true⟩

def mixed : CNF (Fin 7) :=
  (List.finRange 4).flatMap (clauses ∘ gates) ++ [[(6, true), (1, true), (3, false)]]

def combination (choose : Fin 4 → Bool) : Equation 7 :=
  ∑ i, asBit (choose i) • gateRow (gates i)

theorem all_four : combination (fun _ => true) = pairRow 6 0 true := by
  funext k
  cases k with
  | none => decide
  | some i => fin_cases i <;> decide

private theorem count_scan :
    ((LocalWitnessRepair.samples (List.finRange 4)).all fun a =>
      !rowEqual (combination a) (pairRow 6 0 true) || (List.finRange 4).all a) = true := by decide

theorem all_four_needed (a : Fin 4 → Bool) (derived : combination a = pairRow 6 0 true) :
    ∀ i, a i = true := by
  obtain ⟨b, member, agrees⟩ := LocalWitnessRepair.samples_complete (List.finRange 4) a
  have same : b = a := funext (fun j => agrees j (List.mem_finRange _))
  have test := List.all_eq_true.mp count_scan b member
  rw [same] at test
  have equal := (rowEqual_spec _ _).mpr derived
  simp only [equal, Bool.not_true, Bool.false_or] at test
  exact fun i => List.all_eq_true.mp test i (List.mem_finRange _)

theorem hidden_relation : pairRow (6 : Fin 7) 0 true ∈ spanRows (extract mixed) := by
  rw [← all_four]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply inSpan_of_member
  apply row_of_detected _ _ (literal_gate_detected _ _ ?_)
  intro c member
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, member⟩)

theorem mixed_relation (a : Fin 7 → Bool) (model : mixed.eval a = true) : a 6 = !(a 0) :=
  pair_sound mixed 6 0 true hidden_relation a model

private def simpleModel (i : Fin 7) : Bool := i == 6

private theorem simple_holds : mixed.eval simpleModel = true := by decide

theorem cached_eliminates_last : cachedMapping mixed 0 6 = (0, true) := by
  have equal : rowEqual (profile mixed (unit (some 6))) (profile mixed (unit (some 0))) = false := by
    cases h : rowEqual (profile mixed (unit (some 6))) (profile mixed (unit (some 0)))
    · rfl
    · have same := (rowEqual_spec _ _).mp h
      have contradiction := pair_sound mixed 6 0 false
        ((shared_pair_query mixed 6 0 false).mp (by simpa [asBit] using same)) simpleModel simple_holds
      simp [simpleModel, SignedPropagationSubstitution.signedValue] at contradiction
  have opposite : rowEqual (profile mixed (unit (some 6)))
      (profile mixed (unit (some 0)) + profile mixed (bias 7)) = true := by
    apply (rowEqual_spec _ _).mpr
    simpa [asBit] using (shared_pair_query mixed 6 0 true).mpr hidden_relation
  rw [cachedMapping_eq]
  simp [mapping, fromProfiles, equal, opposite]

def triples : List (Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun x =>
    (List.finRange 8).flatMap fun y =>
      (List.finRange 8).filterMap fun z => if x < y ∧ y < z then some (x, y, z) else none

def patterns : List Nat :=
  [6, 1, 1, 4, 2, 5, 3, 4, 4, 2, 7, 2, 4, 4, 0, 0, 0, 0, 2, 7, 5, 2, 3, 4, 3, 7, 2, 4,
   4, 2, 6, 2, 3, 2, 0, 3, 2, 0, 3, 7, 2, 6, 4, 1, 2, 7, 0, 6, 5, 1, 2, 5, 7, 3, 5, 0]

def blind : CNF (Fin 8) :=
  triples.zipWith (fun (x, y, z) k => [(x, !(k.testBit 0)), (y, !(k.testBit 1)), (z, !(k.testBit 2))])
    patterns

theorem blind_size : blind.length = 56 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem blind_scan :
    ((LocalWitnessRepair.samples (List.finRange 8)).all fun a => !blind.eval a) = true := by decide

theorem blind_unsat : ¬ blind.Satisfiable := by
  rintro ⟨a, model⟩
  obtain ⟨b, member, agrees⟩ := LocalWitnessRepair.samples_complete (List.finRange 8) a
  have same : b = a := funext (fun j => agrees j (List.mem_finRange _))
  have no := List.all_eq_true.mp blind_scan b member
  simp [same, model] at no

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem blind_none : (extract blind).length = 0 := by decide

theorem blind_affine_consistent : ∃ a, AffineRelaxationExact.Accepts blind a := by
  have eq : extract blind = [] := List.length_eq_zero_iff.mp blind_none
  exact ⟨fun _ => false, by simp [AffineRelaxationExact.Accepts, eq]⟩

end AffineGateFixtures

#print axioms AffineGateFixtures.all_four_needed
#print axioms AffineGateFixtures.cached_eliminates_last
#print axioms AffineGateFixtures.blind_unsat
#print axioms AffineGateFixtures.blind_none
#print axioms AffineGateFixtures.blind_affine_consistent
