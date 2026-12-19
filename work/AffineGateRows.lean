import BinaryRowRemainder
import ParityGateRecovery

/-! Extract signed parity rows from CNF and share a linear remainder across queries. -/
namespace AffineGateRows

open Cslib.Logic.PL BinaryRowRemainder Submodule
open AffinePivotDefect (F₂ bit_cases)
open BooleanWitnessCircuitCNF (asBit)
open SignedPropagationSubstitution (signedValue Substitution restore rewrite rewrite_eval)
open scoped BigOperators

abbrev Coord (n : Nat) := Option (Fin n)
abbrev Equation (n : Nat) := Row (Coord n)

structure Gate (n : Nat) where
  left : Fin n
  right : Fin n
  output : Fin n
  odd : Bool

def clauses {n : Nat} (g : Gate n) : CNF (Fin n) :=
  [[(g.left, true), (g.right, true), (g.output, signedValue false g.odd)],
   [(g.left, true), (g.right, false), (g.output, signedValue true g.odd)],
   [(g.left, false), (g.right, true), (g.output, signedValue true g.odd)],
   [(g.left, false), (g.right, false), (g.output, signedValue false g.odd)]]

theorem clauses_exact {n : Nat} (g : Gate n) (a : Fin n → Bool) :
    (clauses g).eval a = true ↔ a g.output = signedValue (Bool.xor (a g.left) (a g.right)) g.odd := by
  cases p : a g.left <;> cases q : a g.right <;> cases r : a g.output <;> cases h : g.odd <;>
    simp [clauses, signedValue, Bool.xor, p, q, r, h]

def detects {n : Nat} (f : CNF (Fin n)) (g : Gate n) : Bool :=
  (clauses g).all fun target => f.any fun source => source.all fun l => target.contains l

theorem detects_sound {n : Nat} (f : CNF (Fin n)) (g : Gate n) (a : Fin n → Bool)
    (model : f.eval a = true) (found : detects f g = true) :
    (clauses g).eval a = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro target hc
  obtain ⟨source, inF, contains⟩ := List.any_eq_true.mp (List.all_eq_true.mp found target hc)
  obtain ⟨lit, hl, trueLit⟩ := List.any_eq_true.mp ((CNF.eval_eq_true_iff _ _).mp model source inF)
  have inTarget : lit ∈ target := by simpa using List.all_eq_true.mp contains lit hl
  exact List.any_eq_true.mpr ⟨lit, inTarget, trueLit⟩

theorem literal_gate_detected {n : Nat} (f : CNF (Fin n)) (g : Gate n) (inF : clauses g ⊆ f) :
    detects f g = true := by
  apply List.all_eq_true.mpr
  intro c present
  apply List.any_eq_true.mpr
  refine ⟨c, inF present, List.all_eq_true.mpr (fun l hl => ?_)⟩
  simpa using hl

def candidates (n : Nat) : List (Gate n) :=
  (List.finRange n).flatMap fun x =>
    (List.finRange n).flatMap fun y =>
      (List.finRange n).flatMap fun z => [⟨x, y, z, false⟩, ⟨x, y, z, true⟩]

theorem candidate_mem {n : Nat} (g : Gate n) : g ∈ candidates n := by
  rcases g with ⟨x, y, z, odd⟩
  refine List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨y, List.mem_finRange _, List.mem_flatMap.mpr ⟨z, List.mem_finRange _, ?_⟩⟩⟩
  cases odd <;> simp

private theorem expand_count {A B : Type} (l : List A) (f : A → List B) (c : Nat)
    (same : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    simp [same, ih, Nat.succ_mul, Nat.add_comm]

theorem candidate_count (n : Nat) : (candidates n).length = n * (n * (n * 2)) := by
  unfold candidates
  rw [expand_count _ _ (n * (n * 2)) (fun a => by
    rw [expand_count _ _ (n * 2) (fun b => by rw [expand_count _ _ 2 (fun _ => rfl)]; simp)]
    simp)]
  simp

def unit {n : Nat} (i : Coord n) : Equation n :=
  fun j => if j = i then 1 else 0

def bias (n : Nat) : Equation n := unit none

def gateRow {n : Nat} (g : Gate n) : Equation n :=
  unit (some g.left) + unit (some g.right) + unit (some g.output) + asBit g.odd • bias n

def extract {n : Nat} (f : CNF (Fin n)) : List (Equation n) :=
  ((candidates n).filter (detects f)).map gateRow

theorem row_of_detected {n : Nat} (f : CNF (Fin n)) (g : Gate n) (found : detects f g = true) :
    gateRow g ∈ extract f :=
  List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨candidate_mem g, found⟩, rfl⟩

theorem extract_count {n : Nat} (f : CNF (Fin n)) :
    (extract f).length ≤ n * (n * (n * 2)) := by
  unfold extract
  rw [List.length_map, ← candidate_count n]
  exact List.length_filter_le _ _

def encoded {n : Nat} (a : Fin n → Bool) : Coord n → F₂
  | none => 1
  | some i => asBit (a i)

def evaluate {n : Nat} (a : Fin n → Bool) : Equation n →ₗ[F₂] F₂ where
  toFun r := ∑ j, r j * encoded a j
  map_add' p q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    change (∑ j, (c * p j) * encoded a j) = c * ∑ j, p j * encoded a j
    simp only [mul_assoc, Finset.mul_sum]

@[simp] theorem evaluate_unit {n : Nat} (a : Fin n → Bool) (j : Coord n) :
    evaluate a (unit j) = encoded a j := by
  change (∑ k, (if k = j then (1 : F₂) else 0) * encoded a k) = encoded a j
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ different
    simp [different]
  · simp

private theorem even_bits (p q r b : Bool) :
    asBit p + asBit q + asBit r + asBit b = 0 ↔ r = signedValue (Bool.xor p q) b := by
  cases p <;> cases q <;> cases r <;> cases b <;> decide

theorem evaluate_gate {n : Nat} (a : Fin n → Bool) (g : Gate n) :
    evaluate a (gateRow g) = 0 ↔ (clauses g).eval a = true := by
  rw [clauses_exact]
  simp only [gateRow, map_add, map_smul, evaluate_unit, bias, encoded, smul_eq_mul, mul_one]
  exact even_bits _ _ _ _

theorem extracted_vanishes {n : Nat} (f : CNF (Fin n)) (a : Fin n → Bool)
    (model : f.eval a = true) :
    spanRows (extract f) ≤ LinearMap.ker (evaluate a) := by
  apply Submodule.span_le.mpr
  intro r member
  obtain ⟨g, found, rfl⟩ := List.mem_map.mp member
  exact LinearMap.mem_ker.mpr ((evaluate_gate a g).mpr
    (detects_sound f g a model (List.mem_filter.mp found).2))

def cols (n : Nat) : List (Coord n) := none :: (List.finRange n).map some

theorem cols_all (n : Nat) (j : Coord n) : j ∈ cols n := by
  cases j <;> simp [cols, List.mem_map]

def basis {n : Nat} (f : CNF (Fin n)) : List (Pivot (Coord n)) := echelon (cols n) (extract f)

theorem basis_size {n : Nat} (f : CNF (Fin n)) : (basis f).length ≤ n + 1 := by
  simpa [basis, cols] using echelon_length (cols n) (extract f)

def profile {n : Nat} (f : CNF (Fin n)) : Equation n →ₗ[F₂] Equation n := remainder (basis f)

theorem profile_zero_iff {n : Nat} (f : CNF (Fin n)) (q : Equation n) :
    profile f q = 0 ↔ q ∈ spanRows (extract f) := by
  have covers : ∀ r ∈ extract f, ∀ j ∉ cols n, r j = 0 := fun _ _ j no => (no (cols_all n j)).elim
  have good := echelon_good _ _ covers
  have spans := echelon_span _ _ covers
  unfold profile basis
  rw [remainder_zero_iff _ good, spans]

def pairRow {n : Nat} (x y : Fin n) (odd : Bool) : Equation n :=
  unit (some x) + (unit (some y) + asBit odd • bias n)

private theorem zero_sum_iff {n : Nat} (p q : Equation n) : p + q = 0 ↔ p = q := by
  have twice : q + q = 0 := by
    funext j
    change q j + q j = 0
    rcases bit_cases (q j) with z | o
    · simp [z]
    · rw [o]
      decide
  constructor
  · intro zero
    calc
      p = p + (q + q) := by rw [twice, add_zero]
      _ = q := by rw [← add_assoc, zero, zero_add]
  · rintro rfl
    exact twice

theorem shared_pair_query {n : Nat} (f : CNF (Fin n)) (x y : Fin n) (odd : Bool) :
    profile f (unit (some x)) = profile f (unit (some y)) + asBit odd • profile f (bias n) ↔
      pairRow x y odd ∈ spanRows (extract f) := by
  rw [← profile_zero_iff, pairRow]
  simp only [map_add, map_smul]
  exact (zero_sum_iff _ _).symm

private theorem pair_bits (x y b : Bool) :
    asBit x + (asBit y + asBit b) = 0 ↔ x = signedValue y b := by
  cases x <;> cases y <;> cases b <;> decide

theorem pair_sound {n : Nat} (f : CNF (Fin n)) (x y : Fin n) (odd : Bool)
    (known : pairRow x y odd ∈ spanRows (extract f)) (a : Fin n → Bool) (model : f.eval a = true) :
    a x = signedValue (a y) odd := by
  have zero := LinearMap.mem_ker.mp (extracted_vanishes f a model known)
  apply (pair_bits _ _ _).mp
  simpa only [pairRow, bias, map_add, map_smul, evaluate_unit, encoded, smul_eq_mul, mul_one] using zero

theorem contradiction_sound {n : Nat} (f : CNF (Fin n)) (zero : profile f (bias n) = 0) :
    ¬ f.Satisfiable := by
  intro ⟨a, model⟩
  have mem := (profile_zero_iff f _).mp zero
  have bad := LinearMap.mem_ker.mp (extracted_vanishes f a model mem)
  simp [bias, encoded] at bad

def rowEqual {n : Nat} (p q : Equation n) : Bool := (cols n).all fun j => p j == q j

theorem rowEqual_spec {n : Nat} (p q : Equation n) : rowEqual p q = true ↔ p = q := by
  rw [rowEqual, List.all_eq_true]
  exact ⟨fun h => funext (fun j => beq_iff_eq.mp (h j (cols_all _ j))),
    fun eq j _ => beq_iff_eq.mpr (congrFun eq j)⟩

def fromProfiles {n : Nat} (signature : Fin n → Equation n) (constant : Equation n)
    (representative : Fin n) : Substitution (Fin n) := fun v =>
  if rowEqual (signature v) (signature representative) then (representative, false)
  else if rowEqual (signature v) (signature representative + constant) then (representative, true)
  else (v, false)

def mapping {n : Nat} (f : CNF (Fin n)) (representative : Fin n) : Substitution (Fin n) :=
  let compute := profile f
  fromProfiles (fun v => compute (unit (some v))) (compute (bias n)) representative

theorem mapping_fixes {n : Nat} (f : CNF (Fin n)) (representative : Fin n) (a : Fin n → Bool)
    (model : f.eval a = true) : restore (mapping f representative) a = a := by
  funext v
  unfold mapping fromProfiles restore
  dsimp only
  split
  · rename_i same
    have eq := (rowEqual_spec _ _).mp same
    have sameModel : a v = signedValue (a representative) false := by
      apply pair_sound f v representative false _ a model
      apply (shared_pair_query f v representative false).mp
      simpa [asBit] using eq
    exact sameModel.symm
  · split
    · rename_i opposite
      have eq := (rowEqual_spec _ _).mp opposite
      have otherModel : a v = signedValue (a representative) true := by
        apply pair_sound f v representative true _ a model
        apply (shared_pair_query f v representative true).mp
        simpa [asBit] using eq
      exact otherModel.symm
    · rfl

theorem mixed_rewrite_sat {n : Nat} (f : CNF (Fin n)) (representative : Fin n) :
    (rewrite (mapping f representative) f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, model⟩
    exact ⟨restore (mapping f representative) a, rewrite_eval (mapping f representative) f a ▸ model⟩
  · rintro ⟨a, model⟩
    exact ⟨a, by rw [rewrite_eval, mapping_fixes f representative a model]; exact model⟩

def materialize {n : Nat} (q : Equation n) : Equation n :=
  let constant := q none
  let bits := Vector.ofFn (fun i : Fin n => q (some i))
  fun j => match j with
  | none => constant
  | some i => bits[i.val]

@[simp] theorem materialize_eq {n : Nat} (q : Equation n) : materialize q = q := by
  funext j
  cases j <;> simp [materialize]

def denseBasis {n : Nat} : List (Coord n) → List (Equation n) → List (Pivot (Coord n))
  | [], _ => []
  | i :: rest, rows =>
    match rows.find? (fun p => decide (p i = 1)) with
    | none => denseBasis rest rows
    | some p => (i, p) :: denseBasis rest (rows.map fun q => materialize (cancel i p q))

theorem denseBasis_eq {n : Nat} (coordinates : List (Coord n)) (rows : List (Equation n)) :
    denseBasis coordinates rows = echelon coordinates rows := by
  induction coordinates generalizing rows with
  | nil => rfl
  | cons i tail ih =>
    cases found : rows.find? (fun p => decide (p i = 1)) <;>
      simp [denseBasis, echelon, found, ih]

def denseRemainder {n : Nat} : List (Pivot (Coord n)) → Equation n → Equation n
  | [], q => q
  | p :: tail, q => denseRemainder tail (materialize (cancel p.1 p.2 q))

theorem denseRemainder_eq {n : Nat} (pivots : List (Pivot (Coord n))) (q : Equation n) :
    denseRemainder pivots q = remainder pivots q := by
  induction pivots generalizing q with
  | nil => rfl
  | cons p tail ih => simp [denseRemainder, remainder, ih]

def rowWrites {n : Nat} : List (Coord n) → List (Equation n) → Nat
  | [], _ => 0
  | i :: rest, rows =>
    match rows.find? (fun p => decide (p i = 1)) with
    | none => rowWrites rest rows
    | some p => rows.length + rowWrites rest (rows.map fun q => materialize (cancel i p q))

theorem rowWrites_bound {n : Nat} (coordinates : List (Coord n)) (rows : List (Equation n)) :
    rowWrites coordinates rows ≤ coordinates.length * rows.length := by
  induction coordinates generalizing rows with
  | nil => simp [rowWrites]
  | cons i rest ih =>
    cases found : rows.find? (fun p => decide (p i = 1)) with
    | none =>
      have limit := ih rows
      simp only [rowWrites, found, List.length_cons, Nat.succ_mul]
      omega
    | some p =>
      have limit := ih (rows.map fun q => materialize (cancel i p q))
      simp only [rowWrites, found, List.length_cons, List.length_map, Nat.succ_mul] at *
      omega

def cachedMapping {n : Nat} (f : CNF (Fin n)) (representative : Fin n) : Substitution (Fin n) :=
  let program := denseBasis (cols n) (extract f)
  let compute := denseRemainder program
  let cache := Vector.ofFn (fun v : Fin n => materialize (compute (unit (some v))))
  let constant := materialize (compute (bias n))
  fromProfiles (fun v => cache[v.val]) constant representative

theorem cachedMapping_eq {n : Nat} (f : CNF (Fin n)) (representative : Fin n) :
    cachedMapping f representative = mapping f representative := by
  simp [cachedMapping, mapping, denseBasis_eq, denseRemainder_eq, profile, basis]

theorem cached_rewrite_sat {n : Nat} (f : CNF (Fin n)) (representative : Fin n) :
    (rewrite (cachedMapping f representative) f).Satisfiable ↔ f.Satisfiable := by
  rw [cachedMapping_eq, mixed_rewrite_sat]

end AffineGateRows

#print axioms AffineGateRows.candidate_count
#print axioms AffineGateRows.extracted_vanishes
#print axioms AffineGateRows.shared_pair_query
#print axioms AffineGateRows.contradiction_sound
#print axioms AffineGateRows.mixed_rewrite_sat
#print axioms AffineGateRows.cached_rewrite_sat
#print axioms AffineGateRows.rowWrites_bound
