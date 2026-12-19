import ResidualChoiceConditionalMatching
import ResidualChoiceCoveragePropagationNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.ConditionalMatching

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair
open Propagation (Board Entry)
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev O := encOptionLabel
private abbrev M := encPair encUnary O
private abbrev T := encTargets O
private abbrev N := encUnary
private abbrev Ids := encList N
private abbrev E := encPair M Ids
private abbrev B := encList E
private abbrev ND := encPair N N
private abbrev Ctx := encPair ND B
private abbrev EC := encPair N BatchBinary.encLit
private abbrev Row := encList EC

theorem conditioned_poly : ComputableInPolyTime (fun p : Board × Entry => conditioned p.1 p.2)
    (encPair B E) B := by
  let ctx := encPair B E
  let a := (fst ctx E).snd'.fst'
  let b := (snd ctx E).fst'
  exact filterWithInput (test := fun (p : Board × Entry) (t : Entry) => Propagation.coexist p.2.1 t.1)
    (fst B E) (Propagation.coexist_poly.comp (a.prod b))

private theorem real_poly : ComputableInPolyTime (fun p : Board × Nat => real p.1 p.2) (encPair B N) Row := by
  let ctx := encPair B N
  let i := (fst ctx E).snd'
  let entry := snd ctx E
  have keep := beq entry.fst'.fst' i
  have kept := filterWithInput (test := fun (p : Board × Nat) t => t.1.1 == p.2) (fst B N) keep
  have build := code_poly.comp ((fst M Ids).snd'.snd')
  exact (ComputableInPolyTime.map build).comp kept

private theorem paddedRow_poly : ComputableInPolyTime
    (fun p : ((Nat × Board) × List Nat) × Nat => paddedRow p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair N B) Ids) N) Row := by
  let state := encPair (encPair N B) Ids
  let data := fst state N
  let i := snd state N
  have options := real_poly.comp (data.fst'.snd'.prod i)
  have creditsCost : ComputableInPolyTime credits N Row :=
    (ComputableInPolyTime.map ticket_poly).comp ComputableInPolyTime.range
  have noPadding := contains data.snd' i
  have padding := noPadding.ite (const (encOut := Row) []) (creditsCost.comp data.fst'.fst')
  exact listAppend' options padding

theorem matrix_poly : ComputableInPolyTime
    (fun p : ((Nat × Nat) × Board) × List Nat => matrix p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair Ctx Ids) (encList Row) := by
  let state := encPair Ctx Ids
  let ctx := fst state N
  have args := (ctx.fst'.fst'.snd'.prod ctx.fst'.snd').prod ctx.snd'
  have row := paddedRow_poly.comp (args.prod (snd state N))
  exact mapWithInput (f := fun (p : ((Nat × Nat) × Board) × List Nat) r => paddedRow p.1.1.2 p.1.2 p.2 r)
    (ComputableInPolyTime.range.comp (fst Ctx Ids).fst'.fst') row

theorem probe_poly : ComputableInPolyTime (fun p : ((Nat × Nat) × Board) × Entry => probe p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair Ctx E) encBool := by
  let data := fst Ctx E
  let a := snd Ctx E
  have kept := conditioned_poly.comp (data.snd'.prod a)
  have prepared := (data.fst'.prod kept).prod a.fst'.fst'
  let ctx := fst Ctx N
  have required := Propagation.mandatory_poly.comp (ctx.fst'.fst'.prod ctx.snd')
  have forced := cons' (snd Ctx N) required
  have rows := matrix_poly.comp ((ctx.prod forced).comp prepared)
  exact SemanticSupport.ChoiceMatching.decideMatch_poly.comp rows

theorem step_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Board => step p.1.1 p.1.2 p.2)
    Ctx B :=
  filterWithInput (test := fun (p : (Nat × Nat) × Board) a => probe p.1.1 p.1.2 p.2 a)
    (snd ND B) probe_poly

attribute [local irreducible] step

set_option maxHeartbeats 900000 in
theorem reduce_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Board => reduce p.1.1 p.1.2 p.2)
    Ctx B := by
  let input := snd ND B
  have round : ComputableInPolyTime (fun p : (Nat × Nat) × Board => step p.1.1 p.1.2 p.2) Ctx B := step_poly
  have run := iterateWith (par := fun p : (Nat × Nat) × Board => p.1)
    (step := fun (nd : Nat × Nat) (bs : Board) => step nd.1 nd.2 bs)
    (fst ND B) ((length_list E).comp input) input round input.polyBounded_length
    (fun p k _ => length_encList_sublist E (iterate_sublist p.1.1 p.1.2 p.2 k))
  exact run.of_enc_eq (fun _ => rfl)

private theorem rows_poly : ComputableInPolyTime (fun q : Input => q.1.1.length) Q N :=
  (length_list (encList encVertex)).comp ((id' (encIn := Q)).fst'.fst')

set_option maxHeartbeats 900000 in
theorem deficit_poly : ComputableInPolyTime deficit Q N := by
  have identity : ComputableInPolyTime (fun q : Input => q) Q Q := id'
  have args := ComputableInPolyTime.prod (f := fun q : Input => q)
    (g := fun q : Input => q.1.1.length) identity rows_poly
  have run := ComputableInPolyTime.comp' (f := fun p : Input × Nat => measure p.1 p.2)
    (g := fun q : Input => (q,q.1.1.length)) measure_query_poly args
  exact (optionGetDWithInput run rows_poly).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 900000 in
theorem live_poly : ComputableInPolyTime live Q B := by
  have counts := ComputableInPolyTime.prod (f := fun q : Input => q.1.1.length)
    (g := deficit) rows_poly deficit_poly
  have candidate := ComputableInPolyTime.prod (f := fun q : Input => (q.1.1.length,deficit q))
    (g := Propagation.live) counts Propagation.live_poly
  exact ComputableInPolyTime.comp' (f := fun p : (Nat × Nat) × Board => reduce p.1.1 p.1.2 p.2)
    (g := fun q : Input => ((q.1.1.length,deficit q),Propagation.live q)) reduce_poly candidate

theorem admissible_poly : ComputableInPolyTime (fun p : Input × Targets OptionLabel => admissible p.1 p.2)
    (encPair Q T) encBool := by
  let q := fst Q T
  have prepared := (rows_poly.comp q).prod (live_poly.comp q)
  exact bool_and' verifyMaximum_poly (Propagation.restricted_poly.comp (prepared.prod (snd Q T)))

theorem reducedCertificate_poly : ComputableInPolyTime
    (fun p : Input × Targets OptionLabel => reducedCertificate p.1 p.2) (encPair Q T) encBool :=
  bool_and' admissible_poly (beq coverage_poly (rows_poly.comp (fst Q T)))

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.ConditionalMatching
