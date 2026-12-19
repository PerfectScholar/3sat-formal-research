import EquivalenceDiscoveryFixtures

/-! Recognize common XOR inputs directly in an arbitrary CNF by clause inclusion. -/
namespace ParityGateRecovery

open Cslib.Logic.PL
open PolarityProjection (xorRows xorRows_exact)
open SignedPropagationSubstitution (Substitution restore signedValue rewrite rewrite_eval rename tautology)
open EquivalenceDiscoveryFixtures (V parallel parallel_models collapse one_gate)
open PropagationRepair (opposite)

variable {W : Type} [DecidableEq W]

def gate (f : CNF W) (left right out : W) : Bool :=
  (xorRows left right out).all fun expected =>
    f.any fun supplied => supplied.all fun l => expected.contains l

theorem gate_sound (f : CNF W) (left right out : W) (found : gate f left right out = true)
    (a : W → Bool) (model : f.eval a = true) :
    a out = Bool.xor (a left) (a right) := by
  apply (xorRows_exact a left right out).mp
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro target present
  obtain ⟨supplied, source, covered⟩ := List.any_eq_true.mp (List.all_eq_true.mp found target present)
  obtain ⟨l, member, value⟩ := List.any_eq_true.mp ((CNF.eval_eq_true_iff _ _).mp model supplied source)
  have inTarget : l ∈ target := by
    simpa using List.all_eq_true.mp covered l member
  exact List.any_eq_true.mpr ⟨l, inTarget, value⟩

theorem gate_of_subset (f : CNF W) (left right out : W) (present : xorRows left right out ⊆ f) :
    gate f left right out = true := by
  apply List.all_eq_true.mpr
  intro c inGate
  apply List.any_eq_true.mpr
  refine ⟨c, present inGate, ?_⟩
  exact List.all_eq_true.mpr (fun l hl => by simpa using hl)

omit [DecidableEq W] in
theorem four_scans (f : CNF W) (left right out : W) :
    ((xorRows left right out).flatMap (fun expected => f.map (fun c => (expected, c)))).length =
      4 * f.length := by
  simp [xorRows]
  omega

def mapping (f : CNF W) (left right pivot : W) : Substitution W :=
  fun v => if gate f left right v then (pivot, false) else (v, false)

theorem mapping_fixes (f : CNF W) (left right pivot : W)
    (anchor : gate f left right pivot = true) (a : W → Bool) (model : f.eval a = true) :
    restore (mapping f left right pivot) a = a := by
  funext v
  cases found : gate f left right v
  · simp [restore, mapping, found, signedValue]
  · have first := gate_sound f left right pivot anchor a model
    have second := gate_sound f left right v found a model
    simpa [restore, mapping, found, signedValue] using first.trans second.symm

def compress (f : CNF W) (left right pivot : W) : CNF W :=
  (rewrite (mapping f left right pivot) f).dedup

theorem compress_eval (f : CNF W) (left right pivot : W) (a : W → Bool) :
    (compress f left right pivot).eval a = f.eval (restore (mapping f left right pivot) a) := by
  rw [← rewrite_eval]
  apply Bool.eq_iff_iff.mpr
  simp [compress, CNF.eval_eq_true_iff]

theorem compress_sat (f : CNF W) (left right pivot : W) (anchor : gate f left right pivot = true) :
    (compress f left right pivot).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, model⟩
    exact ⟨restore (mapping f left right pivot) a, compress_eval f left right pivot a ▸ model⟩
  · rintro ⟨a, model⟩
    exact ⟨a, by rw [compress_eval, mapping_fixes f left right pivot anchor a model]; exact model⟩

omit [DecidableEq W] in
theorem parallel_detects (n : Nat) (i : Fin (n + 1)) :
    gate (parallel n) (.inl false) (.inl true) (.inr i) = true := by
  apply gate_of_subset
  intro c inGate
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, inGate⟩

private def modelAt (n : Nat) (left right : Bool) : V n → Bool
  | .inl false => left
  | .inl true => right
  | .inr _ => Bool.xor left right

omit [DecidableEq W] in
private theorem modelAt_holds (n : Nat) (left right : Bool) :
    (parallel n).eval (modelAt n left right) = true :=
  (parallel_models n _).mpr (fun _ => rfl)

omit [DecidableEq W] in
private theorem no_input_gate (n : Nat) (b : Bool) :
    gate (parallel n) (.inl false) (.inl true) (.inl b) = false := by
  cases h : gate (parallel n) (.inl false) (.inl true) (.inl b)
  · rfl
  · have value := gate_sound (parallel n) (.inl false) (.inl true) (.inl b) h
      (modelAt n b (!b)) (modelAt_holds n b (!b))
    cases b <;> simp [modelAt, Bool.xor] at value

omit [DecidableEq W] in
private theorem mapping_parallel (n : Nat) :
    mapping (parallel n) (.inl false) (.inl true) (.inr 0) = collapse n := by
  funext v
  cases v with
  | inl b => simp [mapping, no_input_gate, collapse]
  | inr i => simp [mapping, parallel_detects, collapse]

omit [DecidableEq W] in
theorem generic_recovers_parallel (n : Nat) (a : V n → Bool) :
    (compress (parallel n) (.inl false) (.inl true) (.inr 0)).eval a =
      (xorRows (.inl false) (.inl true) (.inr (0 : Fin (n + 1)))).eval a := by
  rw [compress_eval, mapping_parallel, ← rewrite_eval (collapse n) (parallel n) a]
  exact one_gate n a

omit [DecidableEq W] in
theorem parallel_four_clauses (n : Nat) :
    (compress (parallel n) (.inl false) (.inl true) (.inr 0)).length = 4 := by
  let core : CNF (V n) := xorRows (.inl false) (.inl true) (.inr 0)
  have raw : (parallel n).map (fun c => c.map (rename (collapse n))) =
      (List.finRange (n + 1)).flatMap (fun _ => core) := by
    rw [parallel, List.map_flatMap]
    congr 1
  have noTaut (c : Clause (V n)) (present : c ∈ core) : tautology c = false := by
    simp only [core, xorRows, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl <;> simp [tautology, opposite]
  have member (c : Clause (V n)) :
      c ∈ compress (parallel n) (.inl false) (.inl true) (.inr 0) ↔ c ∈ core := by
    simp only [compress, mapping_parallel, List.mem_dedup, rewrite, List.mem_filter, raw, List.mem_flatMap]
    constructor
    · rintro ⟨⟨_, _, inCore⟩, _⟩
      exact inCore
    · intro inCore
      exact ⟨⟨0, List.mem_finRange _, inCore⟩, by simp [noTaut c inCore]⟩
  have unique : core.Nodup := by simp [core, xorRows]
  have same := (List.perm_ext_iff_of_nodup (List.nodup_dedup _) unique).mpr member
  exact same.length_eq.trans (by simp [core, xorRows])

end ParityGateRecovery

#print axioms ParityGateRecovery.gate_sound
#print axioms ParityGateRecovery.four_scans
#print axioms ParityGateRecovery.compress_sat
#print axioms ParityGateRecovery.generic_recovers_parallel
#print axioms ParityGateRecovery.parallel_four_clauses
