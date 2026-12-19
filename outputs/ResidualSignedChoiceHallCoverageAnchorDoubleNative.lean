import ResidualSignedChoiceHallCoverageAnchorDoublePhases

/-! Charge scheduled propagation, collecting implications, subsumption, and the solver gate. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair C R
private abbrev S := encPair L L
private abbrev SS := encList S
private abbrev J := encPair S (encPair R B)
private abbrev JS := encList J

private theorem opposite_poly : ComputableInPolyTime (PropagationRepair.opposite (V := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem restrict_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat =>
    p.1.restrict p.2.1 p.2.2) (encPair C L) C := by
  unfold CNF.restrict
  fun_prop

theorem cofactor_poly : ComputableInPolyTime cofactor (encPair C S) C := by
  let p := snd C S
  have first := restrict_poly.comp ((fst C S).prod (opposite_poly.comp p.fst'))
  exact restrict_poly.comp (first.prod (opposite_poly.comp p.snd'))

theorem falsified_poly : ComputableInPolyTime falsified (encPair R R) B :=
  allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains (PropagationRepair.opposite l))
    (snd R R) (contains (fst (encPair R R) L).fst' (opposite_poly.comp (snd (encPair R R) L)))

theorem conflict_poly : ComputableInPolyTime conflict F B :=
  anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => falsified (p.2,r)) (fst C R)
    (falsified_poly.comp ((fst F R).snd'.prod (snd F R)))

theorem summarize_poly : ComputableInPolyTime summarize (encPair S F) J := by
  let p := snd S F
  let K := encPair S (encPair C R)
  have work := (fst S F).prod (p.fst'.prod (collect_poly.comp p))
  let result := snd S F
  have read : ComputableInPolyTime (fun p : SeedPair × (CNF Nat × Clause Nat) =>
      (p.1,p.2.2,conflict p.2)) K J :=
    (fst S F).prod (result.snd'.prod (conflict_poly.comp result))
  exact (read.comp work).of_enc_eq (fun _ => rfl)

theorem inspect_poly : ComputableInPolyTime inspect (encPair F S) J := by
  let pair := fst F S
  let key := snd F S
  have select := cofactor_poly.comp (pair.fst'.prod key)
  exact (summarize_poly.comp (key.prod (select.prod pair.snd'))).of_enc_eq (fun _ => rfl)

theorem reports_poly : ComputableInPolyTime reports C JS := by
  let K := encPair F SS
  let cache := (board_poly.fst').prod seeds_poly
  have inspectAll := mapWithInput (f := fun (p : Frame × List SeedPair) seed => inspect (p.1,seed))
    (snd F SS) (inspect_poly.comp ((fst K S).fst'.prod (snd K S)))
  exact (inspectAll.comp cache).of_enc_eq (fun _ => rfl)

private theorem pairClause_poly : ComputableInPolyTime pairClause S R :=
  cons' (fst L L) (cons' (snd L L) (const []))

theorem learned_poly : ComputableInPolyTime learned C C :=
  (map (pairClause_poly.comp (fst S (encPair R B)))).comp
    ((filter (snd S (encPair R B)).snd').comp reports_poly)

private theorem subsumes_poly : ComputableInPolyTime WidthThreeProjection.subsumes (encPair R R) B :=
  allWithInput (fst R R)
    (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

theorem covered_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => covered p.1 p.2) F B :=
  anyWithInput (test := fun (p : CNF Nat × Clause Nat) q => WidthThreeProjection.subsumes (q,p.2))
    (fst C R) (subsumes_poly.comp ((snd F R).prod (fst F R).snd'))

theorem merge_poly : ComputableInPolyTime merge (encPair C C) C := by
  let K := encPair C C
  have kill := covered_poly.comp ((fst K R).snd'.prod (snd K R))
  have active := filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => !covered p.2 r)
    (fst C C) (bool_not.comp kill)
  exact listAppend' (snd C C) active

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  merge_poly.comp (id'.prod learned_poly)

def refineRows (rows : RecordTable) : CNF Nat := reduce (SharedPhases.refineRows rows)

def attempt (q : SignQuery) : Option Bool :=
  let rows := table q
  if gate q rows then decidePrepared (refineRows rows) else none

def run (q : SignQuery) : Option Bool := PureCleanup.resume (q,attempt q)

theorem refined_exact {q : SignQuery} (checked : gate q (table q) = true) :
    (refineRows (table q)).Satisfiable ↔ Feasible q.2.1.toFinset (PairSaturation.options q) :=
  (reduce_sat _).trans (SharedPhases.refined_exact checked)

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

private theorem preserves_decided {f : CNF Nat} {b : Bool} (old : decidePrepared f = some b) :
    decidePrepared (reduce f) = some b := by
  have looked : f.all (fun r => decide (r.length ≤ 2)) = true := by
    by_contra decline
    simp only [decidePrepared,ite_eq_right decline,reduceCtorEq] at old
  have width := reduce_width (k := 2) le_rfl (fun r used => of_decide_eq_true (List.all_eq_true.mp looked r used))
  have ready : (reduce f).all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r used => decide_eq_true (width r used))
  have response : decidePrepared (reduce f) = some (TwoSAT.solve (reduce f)) := by
    rw [decidePrepared,ite_eq_left ready]
  have same := (decidePrepared_exact response).trans ((reduce_sat f).trans (decidePrepared_exact old).symm)
  cases b <;> cases result : TwoSAT.solve (reduce f) <;> simp_all

theorem retains_attempt {q : SignQuery} {b : Bool} (old : SharedPhases.attempt q = some b) :
    attempt q = some b := by
  by_cases checked : gate q (table q) = true
  · rw [attempt,ite_eq_left checked]
    exact preserves_decided (by simpa only [SharedPhases.attempt,ite_eq_left checked] using old)
  · simp only [SharedPhases.attempt,ite_eq_right checked,reduceCtorEq] at old

theorem retains_run {q : SignQuery} {b : Bool} (old : SharedPhases.run q = some b) :
    run q = some b := by
  cases prior : SharedPhases.attempt q with
  | none =>
    have fallback : TightClosure.run q = some b :=
      by simpa [SharedPhases.run,PureCleanup.resume,prior] using old
    cases result : attempt q with
    | none => simp [run,PureCleanup.resume,result,fallback]
    | some c =>
      have equal := (attempt_exact result).trans (TightClosure.run_exact fallback).symm
      cases c <;> cases b <;> simp_all [run,PureCleanup.resume]
  | some c =>
    have equal : c = b := Option.some.inj (by simpa [SharedPhases.run,PureCleanup.resume,prior] using old)
    simp [run,PureCleanup.resume,retains_attempt prior,equal]

private abbrev Q := encSignQuery
private abbrev T := encList (encPair N R)
private abbrev O := encOption B

theorem refineRows_poly : ComputableInPolyTime refineRows T C :=
  (reduce_poly.comp SharedPhases.refineRows_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] refineRows

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have body := decidePrepared_poly.comp (refineRows_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem run_poly : ComputableInPolyTime run Q O :=
  (PureCleanup.resume_poly.comp (id'.prod attempt_poly)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
