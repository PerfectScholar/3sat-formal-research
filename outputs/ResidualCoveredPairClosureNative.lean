import ResidualCoveredPairClosure
import ResidualCoveredPhaseInterfaceNative

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPairProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input)

set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev F := encList C
private abbrev P := encPair C (encPair N N)
private abbrev Result := encOption C

theorem arms_poly : ComputableInPolyTime arms P F := JointPivot.prune_poly.comp JointPivot.pool_poly

private theorem short_poly : ComputableInPolyTime ContextualBinaryPivot.short R B :=
  unary_le' (length_list L) (const 2)

private theorem frame_poly : ComputableInPolyTime frame P C :=
  (filter short_poly).comp PairProjection.outsideRows_poly

private theorem remaining_poly : ComputableInPolyTime remaining P C :=
  (filter (bool_not.comp short_poly)).comp PairProjection.outsideRows_poly

theorem framed_poly : ComputableInPolyTime framed P F :=
  mapWithInput (f := fun p f => frame p ++ f) arms_poly
    (listAppend' (frame_poly.comp (fst P C)) (snd P C))

private theorem absorbing_poly :
    ComputableInPolyTime (fun p : List (CNF Nat) × CNF Nat => absorbing p.1 p.2) (encPair F C) B := by
  let ctx := fst (encPair F C) C
  let f := snd (encPair F C) C
  let narrow : ComputableInPolyTime CoveredPhaseInterface.narrow C B := computableInPolyTime_all_length_le 2
  have all := allWithInput (test := fun (p : List (CNF Nat) × CNF Nat) f =>
    CoveredPhaseInterface.coveredBy f p.2) (fst F C)
    (CoveredPhaseInterface.covered_by_poly.comp (f.prod ctx.snd'))
  exact bool_and' (narrow.comp (snd F C)) all

theorem absorber_poly : ComputableInPolyTime absorber F Result :=
  findWithInput (test := absorbing) id' absorbing_poly

theorem fast_poly : ComputableInPolyTime fast P Result :=
  optionMapWithInput (f := fun p g => PairProjection.outsideRows p ++ g)
    (absorber_poly.comp arms_poly)
    (listAppend' (PairProjection.outsideRows_poly.comp (fst P C)) (snd P C))

theorem semantic_poly : ComputableInPolyTime semantic P Result :=
  optionMapWithInput (f := fun p g => remaining p ++ g)
    (JointPhaseHull.checked_poly.comp framed_poly)
    (listAppend' (remaining_poly.comp (fst P C)) (snd P C))

theorem probe_poly : ComputableInPolyTime probe P Result := by
  have machine := optionElimWithInput (body := fun (_ : Input) g => some g) fast_poly semantic_poly
    ((optionSome C).comp (snd P C))
  exact machine.of_enc_eq (fun p => by cases h : fast p <;> simp [probe,h])

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPairProjection

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPairClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query)
open TwoNameComponentQuotient (Names)
open CoveredPhaseInterface (Footprint)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks
  (findSome_poly)

set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encPair N N
private abbrev ES := encList E
private abbrev Q := encPair C K
private abbrev S := encPair K C
private abbrev MoveEnc := encPair E C
private abbrev SingleMove := encPair N C
private abbrev Result := encOption C
private abbrev Verdict := encOption B

theorem pairs_poly : ComputableInPolyTime pairs C ES := by
  let names := CNF.computableInPolyTime_distinctVars N
  let ctx := fst (encPair C N) N
  let w := snd (encPair C N) N
  let above := filterWithInput (test := fun (p : CNF Nat × Nat) w => decide (p.2 < w))
    (names.comp (fst C N)) (binary_lt' ctx.snd' w)
  let tails := mapWithInput (f := fun (p : CNF Nat × Nat) w => (p.2,w)) above (ctx.snd'.prod w)
  exact flatMapWithInput (f := fun (f : CNF Nat) v =>
    (f.distinctVars.filter (fun w => decide (v < w))).map (v,·)) names tails

theorem pick_poly : ComputableInPolyTime pick Q (encOption MoveEnc) := by
  let q := fst Q E
  let p := snd Q E
  let blocked := bool_or' (contains q.snd' p.fst') (contains q.snd' p.snd')
  let call := CoveredPairProjection.probe_poly.comp (q.fst'.prod p)
  let report := optionMapWithInput (f := fun (q : Query × Ends) g => (q.2,g))
    call ((fst (encPair Q E) C).snd'.prod (snd (encPair Q E) C))
  exact findSome_poly (pairs_poly.comp (fst C K)) (blocked.ite (const none) report)

theorem step_poly : ComputableInPolyTime (fun p : Names × CNF Nat => step p.1 p.2) S C := by
  let q := (snd K C).prod (fst K C)
  let pairResult := optionElimWithInput (body := fun (_ : Names × CNF Nat) (m : Move) => m.2)
    (pick_poly.comp q) (snd K C) (snd S MoveEnc).snd'
  let either := optionElimWithInput (body := fun (_ : Names × CNF Nat) (m : CoveredPhaseInterface.Move) => m.2)
    (CoveredPhaseInterface.pick_poly.comp q) pairResult (snd S SingleMove).snd'
  exact (AutarkyProfile.dedup_poly R).comp either

theorem close_poly : ComputableInPolyTime close Q C := by
  let rounds := (length_list N).comp ((CNF.computableInPolyTime_distinctVars N).comp (fst C K))
  let init := (AutarkyProfile.dedup_poly R).comp (fst C K)
  exact (iterateWith_spec (snd C K) rounds init step_poly
    (fun q _ g => Footprint q.1 g) (fun q => CoveredPhaseInterface.footprint_dedup q.1)
    (fun q _ _ _ known => step_footprint q.2 known) CoveredPhaseInterface.storage_poly
    (fun q _ _ _ known => CoveredPhaseInterface.footprint_storage
      (by rw [length_encPair]; omega) known)).1

private abbrev Task := encPair U C
private abbrev CutTask := encPair Task K

attribute [local irreducible] close CoveredPhaseInterface.finish in
theorem prepare_poly :
    ComputableInPolyTime (fun p : (Nat × CNF Nat) × Names => prepare p.1.1 (p.1.2,p.2))
      CutTask Result := by
  let cut := snd Task K
  let q := (fst Task K).snd'.prod cut
  let pack (p : (Nat × CNF Nat) × Names) := ((p.1.1,close (p.1.2,p.2)),p.2)
  have packed : ComputableInPolyTime pack CutTask CutTask :=
    ((fst Task K).fst'.prod (close_poly.comp q)).prod cut
  have run : ComputableInPolyTime
      ((fun p : (Nat × CNF Nat) × Names => CoveredPhaseInterface.finish p.1.1 (p.1.2,p.2)) ∘ pack)
      CutTask Result := ComputableInPolyTime.comp CoveredPhaseInterface.finish_poly packed
  exact run.of_enc_eq (fun _ => rfl)

theorem candidates_poly : ComputableInPolyTime candidates C (encList K) := by
  let names := CNF.computableInPolyTime_distinctVars N
  let ctx := fst (encPair C E) N
  let v := snd (encPair C E) N
  let reject := bool_or' (beq v ctx.snd'.fst') (beq v ctx.snd'.snd')
  have exclude : ComputableInPolyTime (fun p : CNF Nat × Ends => pinnedExcept p.1 p.2) (encPair C E) K :=
    filterWithInput (test := fun (p : CNF Nat × Ends) v => !(v == p.2.1 || v == p.2.2))
      (names.comp (fst C E)) (bool_not.comp reject)
  exact listAppend' CoveredPhaseInterface.candidates_poly
    (mapWithInput (f := pinnedExcept) pairs_poly exclude)

theorem locate_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => locate p.1 p.2) Task Result :=
  findSome_poly (candidates_poly.comp (snd U C)) prepare_poly

attribute [local irreducible] locate CoveredPhaseInterface.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  have machine := optionElimWithInput (body := fun (_ : Nat × CNF Nat) g => some (TwoSAT.solve g))
    locate_poly CoveredPhaseInterface.solve_with_poly
    ((optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd Task C)))
  exact machine.of_enc_eq (fun p => by cases h : locate p.1 p.2 <;> simp [solveWith,h])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (CheckedBinaryInterface.budget f,f)
  have packed : ComputableInPolyTime pack C Task := CheckedBinaryInterface.budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPairClosure
