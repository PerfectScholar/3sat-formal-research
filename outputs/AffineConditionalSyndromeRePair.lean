import AffineConditionalSyndromeOccurrenceNative

/-! Search over block positions, absorbing each discovered affine sum before table expansion. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.RePair

open Cslib Cslib.BitString SpanQuotient

abbrev Indices := Nat × Nat

def candidates (n : Nat) : List Indices :=
  let positions := List.range n
  positions.flatMap fun i => positions.map fun j => (i,j)

def factors (q : Instance) (ij : Indices) : DensePair.Pair :=
  (q.2.getD ij.1 [], q.2.getD ij.2 [])

def qualifies (q : Instance) (ij : Indices) : Bool :=
  decide (ij.1 < ij.2) && DensePair.dense q.1.length (factors q ij)

def findPair (q : Instance) : Option Indices :=
  (candidates q.2.length).find? (qualifies q)

theorem candidate_iff {n : Nat} {ij : Indices} : ij ∈ candidates n ↔ ij.1 < n ∧ ij.2 < n := by
  rcases ij with ⟨i,j⟩
  constructor
  · intro listed
    obtain ⟨a,ha,where_⟩ := List.mem_flatMap.mp listed
    obtain ⟨b,hb,same⟩ := List.mem_map.mp where_
    cases same
    exact ⟨List.mem_range.mp ha, List.mem_range.mp hb⟩
  · rintro ⟨hi,hj⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem (List.mem_range.mpr hj)⟩

theorem findPair_spec {q : Instance} {ij : Indices} (found : findPair q = some ij) :
    ij.1 < ij.2 ∧ ij.2 < q.2.length ∧ DensePair.dense q.1.length (factors q ij) = true := by
  have inside := candidate_iff.mp (List.mem_of_find?_eq_some found)
  have tests := Bool.and_eq_true_iff.mp (List.find?_some (p := qualifies q) found)
  exact ⟨of_decide_eq_true tests.1,inside.2,tests.2⟩

theorem findPair_none (q : Instance) :
    findPair q = none ↔ ∀ ij : Indices, ij.1 < ij.2 → ij.2 < q.2.length →
      DensePair.dense q.1.length (factors q ij) = false := by
  rw [findPair, List.find?_eq_none]
  constructor
  · intro absent ij hi hj
    have no := absent ij (candidate_iff.mpr ⟨hi.trans hj,hj⟩)
    simpa [qualifies, hi, Bool.not_eq_true] using no
  · intro absent ij used
    have hj := (candidate_iff.mp used).2
    by_cases hi : ij.1 < ij.2
    · simp [qualifies, hi, absent ij hi hj]
    · simp [qualifies, hi]

def eraseAt {α : Type} (xs : List α) (i : Nat) : List α :=
  xs.take i ++ xs.drop (i+1)

theorem eraseAt_eq {α : Type} (xs : List α) (i : Nat) : eraseAt xs i = xs.eraseIdx i :=
  (List.eraseIdx_eq_take_drop_succ xs i).symm

def rest (q : Instance) (ij : Indices) : Blocks := eraseAt (eraseAt q.2 ij.2) ij.1

def grouped (q : Instance) (ij : Indices) : Mixed := (q.1, [factors q ij], rest q ij)

private theorem erasedPermutation {q : Instance} {ij : Indices} (order : ij.1 < ij.2)
    (right : ij.2 < q.2.length) :
    ((factors q ij).1 :: (factors q ij).2 :: rest q ij).Perm q.2 := by
  have left : ij.1 < q.2.length := order.trans right
  have left' : ij.1 < (q.2.eraseIdx ij.2).length := by
    rw [List.length_eraseIdx_of_lt right]
    omega
  have first : (q.2.eraseIdx ij.2)[ij.1] = q.2.getD ij.1 [] := by
    rw [List.getElem_eraseIdx_of_lt left' order, List.getD_eq_getElem _ _ left]
  have second : q.2[ij.2] = q.2.getD ij.2 [] := (List.getD_eq_getElem _ _ right).symm
  have p := (List.getElem_cons_eraseIdx_perm left').cons q.2[ij.2]
  have joins := p.trans (List.getElem_cons_eraseIdx_perm right)
  rw [first, second] at joins
  simpa only [factors, rest, eraseAt_eq] using
    (List.Perm.swap (q.2.getD ij.2 []) (q.2.getD ij.1 []) _).trans joins

private theorem choices_perm {m : Nat} {xs ys : Blocks} (perm : xs.Perm ys) :
    choices m xs = choices m ys := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [choices, ih]
  | swap a b rs =>
    ext z
    change (∃ y ∈ b, ∃ w ∈ choices m (a :: rs), ofList m y + w = z) ↔
      (∃ x ∈ a, ∃ w ∈ choices m (b :: rs), ofList m x + w = z)
    constructor
    · rintro ⟨y, hy, _, ⟨x, hx, r, hr, rfl⟩, h⟩
      exact ⟨x, hx, _, ⟨y, hy, r, hr, rfl⟩, (add_left_comm ..).trans h⟩
    · rintro ⟨x, hx, _, ⟨y, hy, r, hr, rfl⟩, h⟩
      exact ⟨y, hy, _, ⟨x, hx, r, hr, rfl⟩, (add_left_comm ..).trans h⟩
  | trans _ _ lhs rhs => exact lhs.trans rhs

def HasSum (q : Instance) : Prop := ofList q.1.length q.1 ∈ choices q.1.length q.2

def regularize (q : Instance) : Instance := (q.1, projectBlocks q.1.length [] q.2)

theorem regularize_exact (q : Instance) : HasSum (regularize q) ↔ HasSum q := by
  change ofList q.1.length q.1 ∈ choices q.1.length (projectBlocks q.1.length [] q.2) ↔ HasSum q
  rw [choices_project]
  change (∃ v ∈ choices q.1.length q.2, v = ofList q.1.length q.1) ↔
    ofList q.1.length q.1 ∈ choices q.1.length q.2
  exact ⟨fun ⟨_,hv,eq⟩ => eq ▸ hv,fun h => ⟨_,h,rfl⟩⟩

theorem grouped_remainder {q : Instance} {ij : Indices}
    (dense : DensePair.dense q.1.length (factors q ij) = true) :
    (prepare (grouped q ij)).2 =
      projectBlocks q.1.length (loadProjection (grouped q ij)) (rest q ij) := by
  change projectBlocks q.1.length (loadProjection (grouped q ij))
      (DensePair.unpack ([factors q ij].filter (fun p => !DensePair.dense q.1.length p)) ++ rest q ij) = _
  simp [dense, DensePair.unpack]

def step (q : Instance) : Instance :=
  match findPair q with
  | none => q
  | some ij => prepare (grouped q ij)

theorem step_exact (q : Instance) : HasSum (step q) ↔ HasSum q := by
  unfold step
  split
  · rfl
  · rename_i ij pick
    obtain ⟨order,inside,_⟩ := findPair_spec pick
    have eq := choices_perm (m := q.1.length) (erasedPermutation order inside)
    have exactness := prepare_exact (grouped q ij)
    change (ofList q.1.length q.1 ∈
      choices q.1.length ((factors q ij).1 :: (factors q ij).2 :: rest q ij)) ↔
      HasSum (prepare (grouped q ij)) at exactness
    rw [eq] at exactness
    exact exactness.symm

theorem step_count {q : Instance} {ij : Indices} (found : findPair q = some ij) :
    (step q).2.length + 2 = q.2.length := by
  obtain ⟨order,right,dense⟩ := findPair_spec found
  have left' : ij.1 < (q.2.eraseIdx ij.2).length := by
    rw [List.length_eraseIdx_of_lt right]
    omega
  have outLength : (projectBlocks q.1.length (loadProjection (grouped q ij)) (rest q ij)).length =
      (rest q ij).length := List.length_map _
  rw [show step q = prepare (grouped q ij) by simp [step,found], grouped_remainder dense, outLength]
  unfold rest
  rw [eraseAt_eq, eraseAt_eq, List.length_eraseIdx_of_lt left', List.length_eraseIdx_of_lt right]
  omega

theorem saturated_after (n : Nat) (q : Instance) (size : q.2.length ≤ 2*n+1) :
    findPair ((step^[n]) q) = none := by
  induction n generalizing q with
  | zero =>
    cases found : findPair q with
    | none => exact found
    | some ij =>
      have picked := findPair_spec found
      omega
  | succ n ih =>
    cases found : findPair q with
    | none =>
      have same : step q = q := by simp [step,found]
      have stuck (i : Nat) : (step^[i]) q = q := by
        induction i with
        | zero => rfl
        | succ i h => rw [Function.iterate_succ_apply, same, h]
      simpa only [stuck] using found
    | some ij =>
      have drops := step_count found
      rw [Function.iterate_succ_apply]
      exact ih (step q) (by omega)

def close (q : Instance) : Instance := (step^[q.2.length / 2]) (regularize q)

theorem close_exact (q : Instance) : HasSum (close q) ↔ HasSum q := by
  have all (n : Nat) : HasSum ((step^[n]) (regularize q)) ↔ HasSum q := by
    induction n with
    | zero => exact regularize_exact q
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact _).trans ih
  exact all _

theorem close_saturated (q : Instance) : findPair (close q) = none := by
  apply saturated_after
  change (projectBlocks q.1.length [] q.2).length ≤ 2*(q.2.length/2)+1
  rw [projectBlocks, List.length_map]
  omega

def withFallback (runner : Instance → Option Bool) (q : Instance) : Option Bool :=
  (runner (close q)).orElse (fun _ => runner q)

theorem withFallback_exact (runner : Instance → Option Bool)
    (correct : ∀ {q b}, runner q = some b → (b = true ↔ HasSum q))
    {q : Instance} {b : Bool} (found : withFallback runner q = some b) : b = true ↔ HasSum q := by
  cases first : runner (close q) with
  | none =>
    apply correct
    simpa [withFallback, first] using found
  | some v =>
    have same : v = b := by simpa [withFallback, first] using found
    subst b
    exact (correct first).trans (close_exact q)

theorem withFallback_retains (runner : Instance → Option Bool)
    (correct : ∀ {q b}, runner q = some b → (b = true ↔ HasSum q))
    {q : Instance} {b : Bool} (prior : runner q = some b) :
    withFallback runner q = some b := by
  cases first : runner (close q) with
  | none => simp [withFallback, first, prior]
  | some v =>
    have same : v = b := Bool.eq_iff_iff.mpr
      ((correct first).trans ((close_exact q).trans (correct prior).symm))
    simp [withFallback, first, same]

def query (cap : Nat) : Instance → Option Bool := fun q => run cap q.1 q.2

def solve (cap : Nat) : Instance → Option Bool := withFallback (query cap)

def automatic : Instance → Option Bool := withFallback adaptive

theorem solve_exact {cap : Nat} {q : Instance} {b : Bool} (found : solve cap q = some b) :
    b = true ↔ HasSum q :=
  withFallback_exact (query cap) (fun h => run_exact h) found

theorem automatic_exact {q : Instance} {b : Bool} (found : automatic q = some b) :
    b = true ↔ HasSum q :=
  withFallback_exact adaptive (fun h => adaptive_exact h) found

end BooleanWitnessAlgebra.Conditional.Syndrome.RePair
