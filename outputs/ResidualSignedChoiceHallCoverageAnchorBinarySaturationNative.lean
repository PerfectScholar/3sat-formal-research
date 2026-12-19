import ResidualSignedChoiceHallCoverageAnchorBinarySaturation

/-! Native cost for bounded saturation and its use in the covering solver. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1850000

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev C := encCNF
private abbrev S := encPair C B

private theorem update_poly : ComputableInPolyTime update (encPair C C) S := by
  let f := fst C C
  let certificate := snd C C
  have empty : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2.isEmpty) (encPair C C) B :=
    (beq ((length_list R).comp certificate) (const 0)).of_enc_eq (fun ⟨_,ls⟩ => by cases ls <;> rfl)
  exact empty.ite (f.prod (const true)) (merge_poly.prod (const false))

variable (emit : CNF Nat → CNF Nat) (laws : Correct emit)

theorem advance_poly (batch : ComputableInPolyTime emit C C) : ComputableInPolyTime (advance emit) S S := by
  let f := fst C B
  exact (snd C B).ite id' (update_poly.comp (f.prod (batch.comp f)))

private def stateCap (f : CNF Nat) : Nat :=
  let n := (C f).length
  2 * ((n + n * (3*n)) * (8*n+5)) + 2

private theorem stateCap_poly : PolyBounded (fun f : CNF Nat => (C f).length) stateCap := by
  let n : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length) := .self
  have rows := n.add (n.mul ((PolyBounded.const 3).mul n))
  have entry := ((PolyBounded.const 8).mul n).add (.const 5)
  exact (((PolyBounded.const 2).mul (rows.mul entry)).add (.const 2))

include laws in
theorem iteration_storage (f : CNF Nat) (k : Nat) (within : k ≤ wideCount f) :
    (S ((advance emit)^[k] (f,false))).length ≤ stateCap f := by
  let n := (encCNF f).length
  have oldRows : f.length ≤ n := length_le_length_encList R f
  have fuel : k ≤ n := within.trans ((wide_count_le f).trans oldRows)
  have wide : wideCount f ≤ n := (wide_count_le f).trans oldRows
  have count : ((reduce emit)^[k] f).length ≤ n + n * (3*n) :=
    (iteration_count emit laws f k).trans (Nat.add_le_add oldRows (Nat.mul_le_mul fuel (Nat.mul_le_mul_left 3 wide)))
  have fits (r : Clause Nat) (used : r ∈ (reduce emit)^[k] f) : (R r).length ≤ 4*n+2 := by
    obtain ⟨origin,vocabularyBound⟩ := iteration_row_origin emit laws f k used
    rcases origin with old | two
    · have h : (R r).length ≤ n := length_le_encList_of_mem R old
      omega
    · have marks (l : Literal Nat) (found : l ∈ r) : (L l).length ≤ n := by
        obtain ⟨s,hs,hl⟩ := List.mem_flatten.mp (vocabularyBound found)
        exact (length_le_encList_of_mem L hl).trans (length_le_encList_of_mem R hs)
      calc
        (R r).length ≤ r.length * (2*n+1) := length_encList_le L r marks
        _ = 4*n+2 := by rw [two]; omega
  have body := (length_encList_le R ((reduce emit)^[k] f) fits).trans (Nat.mul_le_mul_right _ count)
  have shaped : (C ((reduce emit)^[k] f)).length ≤ (n + n*(3*n))*(8*n+5) := by
    rw [show 2*(4*n+2)+1 = 8*n+5 by omega] at body
    exact body
  rw [S,length_encPair,(operational_iteration emit f _).1]
  simp only [stateCap,encBool_apply,List.length_singleton]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 shaped) 1) 1

include laws in
theorem stabilize_poly (batch : ComputableInPolyTime emit C C) : ComputableInPolyTime (stabilize emit) C C := by
  have initial : ComputableInPolyTime (fun f : CNF Nat => (f,false)) C S := id'.prod (const false)
  have loops := (iterate_spec wide_count_poly initial (advance_poly emit batch)
    (fun f k s => s = (advance emit)^[k] (f,false))
    (fun _ => rfl)
    (fun f k s _ agree => by rw [agree,Function.iterate_succ_apply'])
    (size := stateCap) stateCap_poly
    (fun f k s le h => h.symm ▸ iteration_storage emit laws f k le)).1
  exact ((fst C B).comp loops).of_enc_eq (fun _ => rfl)


abbrev close := stabilize BinaryConflict.upgradedLearned

theorem close_poly : ComputableInPolyTime close C C :=
  stabilize_poly _ projectedCorrect BinaryConflict.upgradedLearned_poly

def decideAfter (p : CNF Nat × Option Bool) : Option Bool :=
  if p.2.isSome then p.2 else decidePrepared (close p.1)

def decideCore (f : CNF Nat) : Option Bool :=
  let prior := DoublePhases.stabilize f
  decideAfter (prior,decidePrepared prior)

theorem decide_after_exact {f : CNF Nat} {b : Bool} (out : decideAfter (f,decidePrepared f) = some b) :
    b = true ↔ f.Satisfiable := by
  cases prior : decidePrepared f with
  | none =>
    have upgraded : decidePrepared (close f) = some b := by simpa [decideAfter,prior] using out
    exact (decidePrepared_exact upgraded).trans (stabilize_sat _ projectedCorrect f)
  | some a =>
    have same : a = b := Option.some.inj (by simpa [decideAfter,prior] using out)
    subst b
    exact decidePrepared_exact prior

theorem decide_core_exact {f : CNF Nat} {b : Bool} (out : decideCore f = some b) :
    b = true ↔ f.Satisfiable :=
  (decide_after_exact out).trans (DoublePhases.stabilize_sat f)

theorem decide_core_retains {f : CNF Nat} {b : Bool} (prior : decidePrepared (DoublePhases.stabilize f) = some b) :
    decideCore f = some b := by
  simp [decideCore,decideAfter,prior]

def attempt (q : SignQuery) : Option Bool :=
  let rows := table q
  if gate q rows then decideCore (SharedPhases.refineRows rows) else none

def run (q : SignQuery) : Option Bool := PureCleanup.resume (q,attempt q)

attribute [local irreducible] decideCore SharedPhases.refineRows

theorem attempt_exact {q : SignQuery} {b : Bool} (out : attempt q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases checked : gate q (table q) = true
  · exact (decide_core_exact (by simpa only [attempt,ite_eq_left checked] using out)).trans
      (SharedPhases.refined_exact checked)
  · simp only [attempt,ite_eq_right checked,reduceCtorEq] at out

theorem run_exact {q : SignQuery} {b : Bool} (out : run q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases got : (attempt q).isSome = true
  · exact attempt_exact (by simpa only [run,PureCleanup.resume,ite_eq_left got] using out)
  · exact TightClosure.run_exact (by simpa only [run,PureCleanup.resume,ite_eq_right got] using out)

theorem retains_attempt {q : SignQuery} {b : Bool} (old : Stabilized.attempt q = some b) :
    attempt q = some b := by
  by_cases checked : gate q (table q) = true
  · rw [attempt,ite_eq_left checked]
    exact decide_core_retains (by simpa only [Stabilized.attempt,Stabilized.refineRows,ite_eq_left checked] using old)
  · simp only [Stabilized.attempt,ite_eq_right checked,reduceCtorEq] at old

theorem retains_run {q : SignQuery} {b : Bool} (old : Stabilized.run q = some b) :
    run q = some b := by
  cases prior : Stabilized.attempt q with
  | none =>
    have fallback : TightClosure.run q = some b :=
      by simpa [Stabilized.run,PureCleanup.resume,prior] using old
    cases result : attempt q with
    | none => simp [run,PureCleanup.resume,result,fallback]
    | some c =>
      have same := (attempt_exact result).trans (TightClosure.run_exact fallback).symm
      cases c <;> cases b <;> simp_all [run,PureCleanup.resume]
  | some c =>
    have same : c = b := Option.some.inj (by simpa [Stabilized.run,PureCleanup.resume,prior] using old)
    simp [run,PureCleanup.resume,retains_attempt prior,same]

private abbrev Q := encSignQuery
private abbrev T := encList (encPair encNat R)
private abbrev O := encOption B
private abbrev A := encPair C O

theorem decide_after_poly : ComputableInPolyTime decideAfter A O :=
  (snd C O).optionIsSome.ite (snd C O) (decidePrepared_poly.comp (close_poly.comp (fst C O)))

theorem decide_core_poly : ComputableInPolyTime decideCore C O :=
  (decide_after_poly.comp ((id'.prod decidePrepared_poly).comp DoublePhases.stabilize_poly)).of_enc_eq (fun f => by rw [decideCore]; rfl)

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have body := decide_core_poly.comp (SharedPhases.refineRows_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem run_poly : ComputableInPolyTime run Q O :=
  (PureCleanup.resume_poly.comp (id'.prod attempt_poly)).of_enc_eq (fun _ => rfl)


end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.BatchSaturation
