import AffineConditionalSyndromeQuotientNative

/-! Close the density rule under its own quotient while retaining candidate pair boundaries. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure

open Cslib Cslib.BitString SpanQuotient

def asInstance (q : Mixed) : Instance := (q.1, DensePair.unpack q.2.1 ++ q.2.2)

def HasSum (q : Mixed) : Prop := ofList q.1.length q.1 ∈ choices q.1.length (asInstance q).2

def projectPair (m : Nat) (code : Program) (p : DensePair.Pair) : DensePair.Pair :=
  (projectBlock m code p.1, projectBlock m code p.2)

def projectPairs (m : Nat) (code : Program) (ps : List DensePair.Pair) : List DensePair.Pair :=
  ps.map (projectPair m code)

theorem project_unpack (m : Nat) (code : Program) (ps : List DensePair.Pair) :
    DensePair.unpack (projectPairs m code ps) = projectBlocks m code (DensePair.unpack ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change projectBlock m code p.1 :: projectBlock m code p.2 ::
        DensePair.unpack (projectPairs m code ps) =
      projectBlock m code p.1 :: projectBlock m code p.2 ::
        projectBlocks m code (DensePair.unpack ps)
    rw [ih]

def regularize (q : Mixed) : Mixed :=
  (q.1, projectPairs q.1.length [] q.2.1, projectBlocks q.1.length [] q.2.2)

theorem regularize_exact (q : Mixed) : HasSum (regularize q) ↔ HasSum q := by
  unfold HasSum regularize asInstance
  dsimp only
  rw [project_unpack]
  have join : projectBlocks q.1.length [] (DensePair.unpack q.2.1 ++ q.2.2) =
      projectBlocks q.1.length [] (DensePair.unpack q.2.1) ++ projectBlocks q.1.length [] q.2.2 :=
    List.map_append ..
  rw [← join]
  change ofList q.1.length q.1 ∈
      (choices q.1.length (projectBlocks q.1.length [] (DensePair.unpack q.2.1 ++ q.2.2))) ↔ _
  rw [choices_project]
  change (∃ v ∈ choices q.1.length (DensePair.unpack q.2.1 ++ q.2.2), v = ofList q.1.length q.1) ↔ _
  exact ⟨fun ⟨_, hv, eq⟩ => eq ▸ hv, fun hv => ⟨_, hv, rfl⟩⟩

def quiet (q : Mixed) : Bool := (selected q.1.length q.2.1).isEmpty

def rejected (q : Mixed) : List DensePair.Pair :=
  q.2.1.filter fun p => !DensePair.dense q.1.length p

def projectRound (q : Mixed) : Mixed :=
  let m := q.1.length
  let code := loadProjection q
  ((prepare q).1, projectPairs m code (rejected q), projectBlocks m code q.2.2)

theorem projectRound_instance (q : Mixed) : asInstance (projectRound q) = prepare q := by
  apply Prod.ext
  · rfl
  change DensePair.unpack (projectPairs q.1.length (loadProjection q) (rejected q)) ++
      projectBlocks q.1.length (loadProjection q) q.2.2 =
    projectBlocks q.1.length (loadProjection q) (DensePair.unpack (rejected q) ++ q.2.2)
  rw [project_unpack]
  exact (List.map_append ..).symm

theorem projectRound_exact (q : Mixed) : HasSum (projectRound q) ↔ HasSum q := by
  change ofList (asInstance (projectRound q)).1.length (asInstance (projectRound q)).1 ∈
    choices (asInstance (projectRound q)).1.length (asInstance (projectRound q)).2 ↔ HasSum q
  rw [projectRound_instance]
  exact (prepare_exact q).symm

def step (q : Mixed) : Mixed := if quiet q then q else projectRound q

theorem step_exact (q : Mixed) : HasSum (step q) ↔ HasSum q := by
  unfold step
  split
  · rfl
  · exact projectRound_exact q

theorem step_pair_count (q : Mixed) (live : quiet q = false) :
    (step q).2.1.length < q.2.1.length := by
  have perm := (List.filter_append_perm (DensePair.dense q.1.length) q.2.1).length_eq
  have count : (selected q.1.length q.2.1).length + (rejected q).length = q.2.1.length := by
    simpa only [List.length_append, selected, rejected] using perm
  have pos : 0 < (selected q.1.length q.2.1).length := by
    change (selected q.1.length q.2.1).isEmpty = false at live
    cases h : selected q.1.length q.2.1 with
    | nil => simp [h] at live
    | cons x xs => simp
  have size : (projectRound q).2.1.length = (rejected q).length := List.length_map _
  rw [show step q = projectRound q by simp [step, live], size]
  omega

theorem quiet_iff (q : Mixed) :
    quiet q = true ↔ ∀ p ∈ q.2.1, DensePair.dense q.1.length p = false := by
  change (q.2.1.filter (DensePair.dense q.1.length)).isEmpty = true ↔ _
  rw [List.isEmpty_iff, List.filter_eq_nil_iff]
  simp only [Bool.not_eq_true]

theorem fixed_iff (q : Mixed) :
    step q = q ↔ ∀ p ∈ q.2.1, DensePair.dense q.1.length p = false := by
  rw [← quiet_iff]
  constructor
  · intro h
    cases flag : quiet q with
    | true => rfl
    | false =>
      have drop := step_pair_count q flag
      rw [h] at drop
      exact (Nat.lt_irrefl _ drop).elim
  · intro h
    simp [step, h]

theorem iterate_exact (q : Mixed) (n : Nat) : HasSum ((step^[n]) q) ↔ HasSum q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_exact _).trans ih

theorem quiet_after (n : Nat) (q : Mixed) (bound : q.2.1.length ≤ n) :
    quiet ((step^[n]) q) = true := by
  induction n generalizing q with
  | zero =>
    have empty : q.2.1 = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
    simp [quiet, selected, empty]
  | succ n ih =>
    by_cases h : quiet q = true
    · have same : step q = q := by simp [step, h]
      have stopped (i : Nat) : (step^[i]) q = q := by
        induction i with
        | zero => rfl
        | succ i fixed => rw [Function.iterate_succ_apply, same, fixed]
      rw [stopped, h]
    · have drop := step_pair_count q (Bool.eq_false_iff.mpr h)
      rw [Function.iterate_succ_apply]
      exact ih (step q) (by omega)

def close (q : Mixed) : Mixed := (step^[q.2.1.length]) (regularize q)

theorem close_exact (q : Mixed) : HasSum (close q) ↔ HasSum q :=
  (iterate_exact ..).trans (regularize_exact q)

theorem close_quiet (q : Mixed) : quiet (close q) = true := by
  apply quiet_after
  change (q.2.1.map (projectPair q.1.length [])).length ≤ q.2.1.length
  simp

theorem close_fixed (q : Mixed) : step (close q) = close q := by
  simp [step, close_quiet]

def solve (cap : Nat) (q : Mixed) : Option Bool :=
  let data := asInstance (close q)
  run cap data.1 data.2

def automatic (q : Mixed) : Option Bool := adaptive (asInstance (close q))

theorem solve_exact {cap : Nat} {q : Mixed} {b : Bool} (ok : solve cap q = some b) :
    b = true ↔ HasSum q :=
  (run_exact ok).trans (close_exact q)

theorem automatic_exact {q : Mixed} {b : Bool} (ok : automatic q = some b) :
    b = true ↔ HasSum q :=
  (adaptive_exact ok).trans (close_exact q)

end BooleanWitnessAlgebra.Conditional.Syndrome.PairClosure
