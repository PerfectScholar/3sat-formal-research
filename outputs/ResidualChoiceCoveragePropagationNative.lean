import ResidualChoiceCoveragePropagation
import ResidualChoiceSupportCoverageNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.Propagation

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev O := encOptionLabel
private abbrev M := encPair encUnary O
private abbrev T := encTargets O
private abbrev Ids := encList encUnary
private abbrev E := encPair M Ids
private abbrev B := encList E
private abbrev R := encList encVertex
private abbrev Counted := encPair encUnary B

theorem table_poly : ComputableInPolyTime (fun p : Input × Targets OptionLabel => table p.1 p.2)
    (encPair Q T) B := by
  let args := fst (encPair Q T) M
  let t := snd (encPair Q T) M
  exact mapWithInput (f := fun (p : Input × Targets OptionLabel) t => (t,support p.1 t))
    (snd Q T) (t.prod (support_poly.comp (args.fst'.prod t)))

theorem coexist_poly : ComputableInPolyTime (fun p : Mark × Mark => coexist p.1 p.2)
    (encPair M M) encBool := by
  let a := fst M M
  let b := snd M M
  have rows := bool_not.comp (beq a.fst' b.fst')
  have colors := bool_not.comp (beq a.snd'.snd' b.snd'.snd')
  exact bool_or' (beq a b) (bool_and' rows colors)

private theorem hasPartner_poly : ComputableInPolyTime (fun p : (Board × Entry) × Nat => hasPartner p.1.1 p.1.2 p.2)
    (encPair (encPair B E) encUnary) encBool := by
  let ctx := encPair (encPair B E) encUnary
  let args := fst ctx E
  let b := snd ctx E
  have row := contains b.snd' args.snd'
  have ok := coexist_poly.comp (args.fst'.snd'.fst'.prod b.fst')
  exact anyWithInput
    (test := fun (p : (Board × Entry) × Nat) (t : Entry) => t.2.contains p.2 && coexist p.1.2.1 t.1)
    ((fst (encPair B E) encUnary).fst') (bool_and' row ok)

private theorem survives_poly : ComputableInPolyTime (fun p : (Nat × Board) × Entry => survives p.1.1 p.1.2 p.2)
    (encPair Counted E) encBool := by
  let ctx := encPair Counted E
  let args := fst ctx encUnary
  let r := snd ctx encUnary
  let n := (fst Counted E).fst'
  have check := hasPartner_poly.comp ((args.fst'.snd'.prod args.snd').prod r)
  exact allWith (test := fun (p : ((Nat × Board) × Entry) × Nat) => hasPartner p.1.1.2 p.1.2 p.2)
    check id' (ComputableInPolyTime.range.comp n)

theorem step_poly : ComputableInPolyTime (fun p : Nat × Board => step p.1 p.2) Counted B :=
  filterWithInput (test := fun (p : Nat × Board) (a : Entry) => survives p.1 p.2 a)
    (snd encUnary B) survives_poly

theorem reduce_poly : ComputableInPolyTime (fun p : Nat × Board => reduce p.1 p.2) Counted B := by
  let input := snd encUnary B
  exact iterateWith (par := Prod.fst) (step := step) (fst encUnary B) ((length_list E).comp input)
    input step_poly input.polyBounded_length
    (fun p k _ => length_encList_sublist E (iterate_sublist p.1 p.2 k))

private theorem rows_poly : ComputableInPolyTime (fun q : Input => q.1.1.length) Q encUnary :=
  (length_list R).comp ((id' (encIn := Q)).fst'.fst')

theorem live_poly : ComputableInPolyTime live Q B := by
  have input := table_poly.comp ((id' (encIn := Q)).prod marked_poly)
  exact reduce_poly.comp (rows_poly.prod input)

theorem mandatory_poly : ComputableInPolyTime (fun p : Nat × Board => mandatory p.1 p.2) Counted Ids := by
  let ctx := encPair Counted encUnary
  let args := fst ctx E
  let entry := snd ctx E
  have different := bool_not.comp (beq entry.fst'.fst' args.snd')
  have containsRow := contains entry.snd' args.snd'
  have witness := anyWithInput (test := fun (p : (Nat × Board) × Nat) (b : Entry) =>
    (b.1.1 != p.2) && b.2.contains p.2)
    ((fst Counted encUnary).snd') (bool_and' different containsRow)
  exact filterWithInput (test := fun (p : Nat × Board) r =>
    !p.2.any (fun b => (b.1.1 != r) && b.2.contains r))
    (ComputableInPolyTime.range.comp (fst encUnary B)) (bool_not.comp witness)

theorem restricted_poly : ComputableInPolyTime
    (fun p : (Nat × Board) × Targets OptionLabel => restricted p.1.1 p.1.2 p.2)
    (encPair Counted T) encBool := by
  let args := fst Counted T
  let candidates := snd Counted T
  have keep := (ComputableInPolyTime.map (fst M Ids)).comp args.snd'
  have present := allWith (test := fun (p : Targets OptionLabel × Mark) => p.1.contains p.2)
    (contains (fst T M) (snd T M)) keep candidates
  have own := (ComputableInPolyTime.map (fst encUnary O)).comp candidates
  have must := mandatory_poly.comp args
  have holds := allWith (test := fun (p : List Nat × Nat) => p.1.contains p.2)
    (contains (fst Ids encUnary) (snd Ids encUnary)) own must
  exact bool_and' present holds

theorem admissible_poly :
    ComputableInPolyTime (fun p : Input × Targets OptionLabel => admissible p.1 p.2) (encPair Q T) encBool := by
  let q := fst Q T
  let data := (rows_poly.comp q).prod (live_poly.comp q)
  exact bool_and' verifyMaximum_poly (restricted_poly.comp (data.prod (snd Q T)))

theorem reducedCertificate_poly :
    ComputableInPolyTime (fun p : Input × Targets OptionLabel => reducedCertificate p.1 p.2)
      (encPair Q T) encBool :=
  bool_and' admissible_poly (beq coverage_poly (rows_poly.comp (fst Q T)))

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.Propagation
