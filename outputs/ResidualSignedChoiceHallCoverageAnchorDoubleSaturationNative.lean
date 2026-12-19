import ResidualSignedChoiceHallCoverageAnchorDoubleSaturation

/-! Native binary cost of repeating the shared phase reduction to convergence. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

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

theorem advance_poly : ComputableInPolyTime advance S S := by
  let f := fst C B
  exact (snd C B).ite id' (update_poly.comp (f.prod (learned_poly.comp f)))

theorem wide_count_poly : ComputableInPolyTime wideCount C encUnary :=
  (length_list R).comp (filter (unary_lt' (const 2) (length_list L)))

private def stateCap (f : CNF Nat) : Nat :=
  let n := (C f).length
  2 * ((n + n * (3*n)) * (8*n+5)) + 2

private theorem stateCap_poly : PolyBounded (fun f : CNF Nat => (C f).length) stateCap := by
  let n : PolyBounded (fun f : CNF Nat => (C f).length) (fun f => (C f).length) := .self
  have rows := n.add (n.mul ((PolyBounded.const 3).mul n))
  have entry := ((PolyBounded.const 8).mul n).add (.const 5)
  exact (((PolyBounded.const 2).mul (rows.mul entry)).add (.const 2))

theorem iteration_storage (f : CNF Nat) (k : Nat) (within : k ≤ wideCount f) :
    (S (advance^[k] (f,false))).length ≤ stateCap f := by
  let n := (encCNF f).length
  have oldRows : f.length ≤ n := length_le_length_encList R f
  have fuel : k ≤ n := within.trans ((wide_count_le f).trans oldRows)
  have wide : wideCount f ≤ n := (wide_count_le f).trans oldRows
  have count : (reduce^[k] f).length ≤ n + n * (3*n) :=
    (iteration_count f k).trans (Nat.add_le_add oldRows (Nat.mul_le_mul fuel (Nat.mul_le_mul_left 3 wide)))
  have fits (r : Clause Nat) (used : r ∈ reduce^[k] f) : (R r).length ≤ 4*n+2 := by
    obtain ⟨origin,vocabularyBound⟩ := iteration_row_origin f k used
    rcases origin with old | two
    · have h : (R r).length ≤ n := length_le_encList_of_mem R old
      omega
    · have marks (l : Literal Nat) (found : l ∈ r) : (L l).length ≤ n := by
        obtain ⟨s,hs,hl⟩ := List.mem_flatten.mp (vocabularyBound found)
        exact (length_le_encList_of_mem L hl).trans (length_le_encList_of_mem R hs)
      calc
        (R r).length ≤ r.length * (2*n+1) := length_encList_le L r marks
        _ = 4*n+2 := by rw [two]; omega
  have body := (length_encList_le R (reduce^[k] f) fits).trans (Nat.mul_le_mul_right _ count)
  have shaped : (C (reduce^[k] f)).length ≤ (n + n*(3*n))*(8*n+5) := by
    rw [show 2*(4*n+2)+1 = 8*n+5 by omega] at body
    exact body
  rw [S,length_encPair,(operational_iteration f _).1]
  simp only [stateCap,encBool_apply,List.length_singleton]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 shaped) 1) 1

theorem stabilize_poly : ComputableInPolyTime stabilize C C := by
  have initial : ComputableInPolyTime (fun f : CNF Nat => (f,false)) C S := id'.prod (const false)
  have loops := (iterate_spec wide_count_poly initial advance_poly
    (fun f k s => s = advance^[k] (f,false))
    (fun _ => rfl)
    (fun f k s _ agree => by rw [agree,Function.iterate_succ_apply'])
    (size := stateCap) stateCap_poly
    (fun f k s le h => h.symm ▸ iteration_storage f k le)).1
  exact ((fst C B).comp loops).of_enc_eq (fun _ => rfl)

private theorem keeps_decided_formula {f : CNF Nat} {b : Bool}
    (old : decidePrepared (reduce f) = some b) : decidePrepared (stabilize f) = some b := by
  have every : (reduce f).all (fun r => decide (r.length ≤ 2)) = true := by
    by_contra no
    simp only [decidePrepared,ite_eq_right no,reduceCtorEq] at old
  have empty : wideCount (reduce f) = 0 := by
    have none : wideRows (reduce f) = [] := List.filter_eq_nil_iff.mpr (fun r used => by
      have width : r.length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp every r used)
      simp [Nat.not_lt_of_ge width])
    simp [wideCount,none]
  have noNew : learned (reduce f) = [] := by
    have count := learned_count_wide (reduce f)
    rw [empty,Nat.mul_zero,Nat.le_zero] at count
    exact List.length_eq_zero_iff.mp count
  exact (congrArg decidePrepared (stabilize_of_first_closed noNew)).trans old

namespace Stabilized

def refineRows (rows : RecordTable) : CNF Nat := stabilize (SharedPhases.refineRows rows)

def attempt (q : SignQuery) : Option Bool :=
  let rows := table q
  if gate q rows then decidePrepared (refineRows rows) else none

def run (q : SignQuery) : Option Bool := PureCleanup.resume (q,attempt q)

theorem refined_exact {q : SignQuery} (checked : gate q (table q) = true) :
    (refineRows (table q)).Satisfiable ↔ Feasible q.2.1.toFinset (PairSaturation.options q) :=
  (stabilize_sat _).trans (SharedPhases.refined_exact checked)

theorem attempt_exact {q : SignQuery} {b : Bool} (out : attempt q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases checked : gate q (table q) = true
  · exact (decidePrepared_exact (by simpa only [attempt,ite_eq_left checked] using out)).trans
      (refined_exact checked)
  · simp only [attempt,ite_eq_right checked,reduceCtorEq] at out

theorem run_exact {q : SignQuery} {b : Bool} (out : run q = some b) :
    b = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q) := by
  by_cases got : (attempt q).isSome = true
  · exact attempt_exact (by simpa only [run,PureCleanup.resume,ite_eq_left got] using out)
  · exact TightClosure.run_exact (by simpa only [run,PureCleanup.resume,ite_eq_right got] using out)

attribute [local irreducible] SharedPhases.refineRows reduce stabilize

theorem retains_attempt {q : SignQuery} {b : Bool} (old : DoublePhases.attempt q = some b) :
    attempt q = some b := by
  by_cases checked : gate q (table q) = true
  · rw [attempt,ite_eq_left checked,refineRows]
    exact keeps_decided_formula (by
      simpa only [DoublePhases.attempt,DoublePhases.refineRows,ite_eq_left checked] using old)
  · simp only [DoublePhases.attempt,ite_eq_right checked,reduceCtorEq] at old

theorem retains_run {q : SignQuery} {b : Bool} (old : DoublePhases.run q = some b) :
    run q = some b := by
  cases prior : DoublePhases.attempt q with
  | none =>
    have fallback : TightClosure.run q = some b :=
      by simpa [DoublePhases.run,PureCleanup.resume,prior] using old
    cases result : attempt q with
    | none => simp [run,PureCleanup.resume,result,fallback]
    | some c =>
      have same := (attempt_exact result).trans (TightClosure.run_exact fallback).symm
      cases c <;> cases b <;> simp_all [run,PureCleanup.resume]
  | some c =>
    have same : c = b := Option.some.inj (by simpa [DoublePhases.run,PureCleanup.resume,prior] using old)
    simp [run,PureCleanup.resume,retains_attempt prior,same]

private abbrev Q := encSignQuery
private abbrev T := encList (encPair encNat R)
private abbrev O := encOption B

theorem refineRows_poly : ComputableInPolyTime refineRows T C :=
  (stabilize_poly.comp SharedPhases.refineRows_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] refineRows

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have body := decidePrepared_poly.comp (refineRows_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem run_poly : ComputableInPolyTime run Q O :=
  (PureCleanup.resume_poly.comp (id'.prod attempt_poly)).of_enc_eq (fun _ => rfl)

end Stabilized

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
