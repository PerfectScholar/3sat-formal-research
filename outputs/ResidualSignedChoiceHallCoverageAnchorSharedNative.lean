import ResidualSignedChoiceHallCoverageAnchorSharedPhases

/-! Charge the shared scans and their use before the final binary gate. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := encPair C R
private abbrev I := encPair F R
private abbrev U := encPair R L
private abbrev V := encList N
private abbrev J := encPair N (encPair R R)
private abbrev E := ParityReach.encEdge
private abbrev ES := ParityReach.encEdges
private abbrev JS := encList J

private theorem opposite_poly : ComputableInPolyTime (PropagationRepair.opposite (V := Nat)) L L := by
  exact (fst N B).prod (bool_not.comp (snd N B))

theorem enables_poly : ComputableInPolyTime (fun p : (Clause Nat × Literal Nat) × Clause Nat =>
    enables p.1.1 p.1.2 p.2) (encPair U R) B := by
  let A := encPair U R
  let p := fst A L
  let lit := snd A L
  have bit := beq lit p.fst'.snd'
  have old := contains p.fst'.fst' (opposite_poly.comp lit)
  have all := allWithInput
    (test := fun (p : (Clause Nat × Literal Nat) × Clause Nat) l =>
      (l == p.1.2) || p.1.1.contains (PropagationRepair.opposite l))
    (snd U R) (bool_or' bit old)
  exact bool_and' (contains (snd U R) (fst U R).snd') all

theorem learns_poly : ComputableInPolyTime (fun p : (Frame × Clause Nat) × Literal Nat =>
    learns p.1 p.2) (encPair I L) B := by
  let A := encPair I L
  let p := fst A R
  have source := (fst I L).fst'.fst'
  have one := enables_poly.comp ((p.fst'.snd'.prod p.snd').prod (snd A R))
  have existsRow := anyWithInput
    (test := fun (p : (Frame × Clause Nat) × Literal Nat) r => enables p.1.2 p.2 r) source one
  exact bool_or' (contains (fst I L).snd' (snd I L)) existsRow

theorem step_poly : ComputableInPolyTime step I R :=
  filterWithInput (fst F R).snd' learns_poly

theorem collect_poly : ComputableInPolyTime collect F R := by
  let letters := snd C R
  have compute := (iterateWith_spec (id' (encIn := F))
    ((length_list L).comp letters) (const ([] : Clause Nat)) step_poly
    (fun (p : Frame) _ s => s.Sublist p.2)
    (fun p => List.nil_sublist p.2)
    (fun p _ s _ _ => step_sublist (p,s))
    (size := fun p : Frame => (R p.2).length)
    letters.polyBounded_length
    (fun _ _ _ _ h => length_encList_sublist L h)).1
  exact compute.of_enc_eq (fun _ => rfl)

private theorem vocab_poly : ComputableInPolyTime vocabulary C R :=
  (AutarkyProfile.dedup_poly L).comp (flatten L)

theorem board_poly : ComputableInPolyTime board C (encPair F V) :=
  (id'.prod vocab_poly).prod (CNF.computableInPolyTime_distinctVars N)

theorem packet_poly : ComputableInPolyTime packet (encPair F N) J := by
  let core := fst F N
  let root := snd F N
  have after (b : Bool) :=
    collect_poly.comp (((Probe.restrictAt_poly b).comp (core.fst'.prod root)).prod core.snd')
  exact root.prod ((after false).prod (after true))

theorem packets_poly : ComputableInPolyTime packets (encPair F V) JS :=
  mapWithInput (f := fun (p : Board) v => packet (p.1,v)) (snd F V)
    (packet_poly.comp ((fst (encPair F V) N).fst'.prod (snd (encPair F V) N)))

theorem pairEdges_poly : ComputableInPolyTime pairEdges (encPair J N) ES := by
  let A := encPair J N
  let p := fst J N
  let v := snd J N
  have make (b : Bool) : ComputableInPolyTime (fun q : Packet × Nat => (q.1.1,q.2,b)) A E :=
    p.fst'.prod (v.prod (const b))
  let names := (fst A E).snd'
  let record := (fst A E).fst'
  let bit := (snd A E).snd'.snd'
  have accepts : ComputableInPolyTime (fun q : (Packet × Nat) × ParityReach.Edge =>
      confirms q.1.1 q.1.2 q.2.2.2) (encPair A E) B :=
    bool_and' (contains record.snd'.fst' (names.prod bit))
      (contains record.snd'.snd' (names.prod (bool_not.comp bit)))
  have candidates := cons' (make false) (cons' (make true) (const []))
  have select := (binary_lt' p.fst' v).ite
    (filterWithInput (test := fun (p : Packet × Nat) e => confirms p.1 p.2 e.2.2) candidates accepts)
    (const [])
  exact select.of_enc_eq (fun q => by by_cases order : q.1.1 < q.2 <;> simp [pairEdges,order])

theorem packetEdges_poly : ComputableInPolyTime packetEdges (encPair V J) ES :=
  flatMapWithInput (f := fun (p : List Nat × Packet) v => pairEdges (p.2,v)) (fst V J)
    (pairEdges_poly.comp ((fst (encPair V J) N).snd'.prod (snd (encPair V J) N)))

theorem combine_poly : ComputableInPolyTime combine (encPair V JS) ES :=
  flatMapWithInput (f := fun (p : List Nat × List Packet) r => packetEdges (p.1,r)) (snd V JS)
    (packetEdges_poly.comp ((fst (encPair V JS) J).fst'.prod (snd (encPair V JS) J)))

theorem extract_poly : ComputableInPolyTime extract C ES :=
  combine_poly.comp (((snd F V).prod packets_poly).comp board_poly)

theorem narrow_poly : ComputableInPolyTime narrow C C := by
  have reduce : ComputableInPolyTime (fun p : CNF Nat × List ParityReach.Edge =>
      HornPair.quotientWith p.1 p.2) (encPair C ES) C :=
    HornPair.quotientWith_poly.of_enc_eq (fun _ => rfl)
  have size := (length_list E).comp (snd C ES)
  have empty : ComputableInPolyTime (fun p : CNF Nat × List ParityReach.Edge => p.2.isEmpty)
      (encPair C ES) B :=
    (beq size (const 0)).of_enc_eq (fun ⟨_,es⟩ => by cases es <;> rfl)
  exact ((empty.ite (fst C ES) (HornPair.clean_poly.comp reduce)).comp
    (id'.prod extract_poly)).of_enc_eq (fun _ => rfl)

def refineRows (rows : RecordTable) : CNF Nat := narrow (PureCleanup.reduce rows)

def attempt (q : SignQuery) : Option Bool :=
  let rows := table q
  if gate q rows then decidePrepared (refineRows rows) else none

def run (q : SignQuery) : Option Bool := PureCleanup.resume (q,attempt q)

theorem refined_exact {q : SignQuery} (checked : gate q (table q) = true) :
    (refineRows (table q)).Satisfiable ↔ Feasible q.2.1.toFinset (PairSaturation.options q) :=
  (narrow_sat _).trans (PureCleanup.reduce_exact checked)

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

private theorem preserved_prepared {f : CNF Nat} {b : Bool} (old : decidePrepared f = some b) :
    decidePrepared (narrow f) = some b := by
  have looked : f.all (fun r => decide (r.length ≤ 2)) = true := by
    by_contra decline
    simp only [decidePrepared,ite_eq_right decline,reduceCtorEq] at old
  have width := narrow_width (fun r used => of_decide_eq_true (List.all_eq_true.mp looked r used))
  have ready : (narrow f).all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun r used => decide_eq_true (width r used))
  have new : decidePrepared (narrow f) = some (TwoSAT.solve (narrow f)) := by
    rw [decidePrepared,ite_eq_left ready]
  have equal := (decidePrepared_exact new).trans ((narrow_sat f).trans (decidePrepared_exact old).symm)
  cases b <;> cases result : TwoSAT.solve (narrow f) <;> simp_all

theorem retains_attempt {q : SignQuery} {b : Bool} (old : PureCleanup.attempt q = some b) :
    attempt q = some b := by
  by_cases checked : gate q (table q) = true
  · rw [attempt,ite_eq_left checked]
    exact preserved_prepared (by simpa only [PureCleanup.attempt,ite_eq_left checked] using old)
  · simp only [PureCleanup.attempt,ite_eq_right checked,reduceCtorEq] at old

theorem retains_run {q : SignQuery} {b : Bool} (old : PureCleanup.run q = some b) :
    run q = some b := by
  cases prior : PureCleanup.attempt q with
  | none =>
    have fallback : TightClosure.run q = some b := by simpa [PureCleanup.run,PureCleanup.resume,prior] using old
    cases result : attempt q with
    | none => simp [run,PureCleanup.resume,result,fallback]
    | some c =>
      have equal := (attempt_exact result).trans (TightClosure.run_exact fallback).symm
      cases c <;> cases b <;> simp_all [run,PureCleanup.resume]
  | some c =>
    have equal : c = b := Option.some.inj (by simpa [PureCleanup.run,PureCleanup.resume,prior] using old)
    simp [run,PureCleanup.resume,retains_attempt prior,equal]

private abbrev Q := encSignQuery
private abbrev T := encList (encPair N R)
private abbrev O := encOption B

theorem refineRows_poly : ComputableInPolyTime refineRows T C :=
  (narrow_poly.comp PureCleanup.reduce_poly).of_enc_eq (fun _ => rfl)

attribute [local irreducible] refineRows

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have body := decidePrepared_poly.comp (refineRows_poly.comp (snd Q T))
  exact (gate_poly.ite body (const none)).comp (id'.prod table_poly)

theorem run_poly : ComputableInPolyTime run Q O :=
  (PureCleanup.resume_poly.comp (id'.prod attempt_poly)).of_enc_eq (fun _ => rfl)

def comparison (last : Bool) : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],
    [(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
    [(0,false),(1,false),(2,true)],[(0,false),(1,false),(2,last)]]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem shared_comparison :
    decidePrepared (PureSweep.prepare (comparison true)) = none ∧
    decidePrepared (PureSweep.prepare (comparison false)) = none ∧
    decidePrepared (narrow (PureSweep.prepare (comparison true))) = some true ∧
    decidePrepared (narrow (PureSweep.prepare (comparison false))) = some false := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases
