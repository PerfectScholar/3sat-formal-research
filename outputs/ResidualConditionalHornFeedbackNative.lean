import ResidualConditionalHornFeedbackDecision
import ResidualConditionalHornFeedbackModelNative
import ResidualConditionalHornPortNative
import ResidualAffineObservationRankSharedShape

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (shortWords_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev J := encPair C Ns
private abbrev Js := encList J
private abbrev O := encOption B
private abbrev S := encPair C O
private abbrev Q := encPair C (encPair Js Ns)
private abbrev Reply := encOption (encOption R)
private abbrev Rs := encList Reply

private theorem key_poly : ComputableInPolyTime literalKey L N := by
  let two := binary_mul' (const (encOut := N) 2) (fst N B)
  let bit := (snd N B).ite (const (encOut := N) 1) (const (encOut := N) 0)
  exact (binary_add' two bit).of_enc_eq (fun ⟨v,b⟩ => by cases b <;> rfl)

attribute [local irreducible] literalKey in
private theorem normalize_poly : ComputableInPolyTime normalize R R := by
  let x := (fst (encPair R L) L).snd'
  let y := snd (encPair R L) L
  exact insertionSortWithInput (r := fun (_ : Row) a b => literalKey a ≤ literalKey b) id'
    (binary_le' (key_poly.comp x) (key_poly.comp y))

private theorem blocker_poly : ComputableInPolyTime blocker R R :=
  normalize_poly.comp (map ((fst N B).prod (bool_not.comp (snd N B))))

attribute [local irreducible] blocker CNF.restrictList Regional.decideRegion explain in
theorem inspect_poly : ComputableInPolyTime (fun p : Names × Job => inspect p.1 p.2)
    (encPair Ns J) Reply := by
  let query := encPair Ns J
  let job := snd Ns J
  let v := snd query N
  let bit := contains (fst query N).fst' v
  let pins := mapWithInput (f := fun (p : Names × Job) v => (v,p.1.contains v))
    job.snd' (v.prod bit)
  let data := job.fst'.prod pins
  let probe := Regional.decide_region_poly.comp SemanticSupport.FloodClosure.restrictList_poly
  let good := beq probe (const (encOut := O) (some true))
  let deny := (optionSome R).comp (blocker_poly.comp (snd (encPair C R) R))
  have report : ComputableInPolyTime (fun p : Rows × List Lit =>
      (explain p.1 p.2).map (some ∘ blocker)) (encPair C R) Reply :=
    optionMapWithInput (f := fun (_ : Rows × List Lit) pins => some (blocker pins)) explain_poly deny
  exact (good.ite (const (some none)) report).comp data

private theorem admissible_poly :
    ComputableInPolyTime (fun p : Names × Row => admissible p.1 p.2) (encPair Ns R) B := by
  let input := encPair Ns R
  let item := snd input L
  let names := (fst input L).fst'
  let thin := unary_le' ((length_list L).comp (snd Ns R)) (const 3)
  let within := allWithInput (test := fun (p : Names × Row) l => p.1.contains l.1)
    (snd Ns R) (contains names item.fst')
  exact bool_and' thin within

private theorem clauses_poly :
    ComputableInPolyTime (fun rs : List Report => rs.filterMap Option.join) Rs C := by
  let one : ComputableInPolyTime (Option.toList (α := Row)) (encOption R) C :=
    (optionElimWithInput (body := fun (_ : Option Row) r => [r]) id' (const [])
      (cons' (snd (encOption R) R) (const []))).of_enc_eq (fun p => by cases p <;> rfl)
  have either : ComputableInPolyTime (fun r : Report => r.join.toList) Reply C :=
    (optionElimWithInput (body := fun (_ : Report) r => r.toList) id' (const [])
      (one.comp (snd Reply (encOption R)))).of_enc_eq (fun p => by cases p <;> rfl)
  exact (flatMapWithInput (f := fun (_ : List Report) entry => entry.join.toList) id'
    (either.comp (snd Rs Reply))).of_enc_eq (fun rs => by rw [List.filterMap_eq_flatMap_toList]; rfl)

private abbrev Batch := encPair Ns (encPair C Rs)

attribute [local irreducible] admissible in
private theorem new_rows_poly :
    ComputableInPolyTime (fun p : Names × Rows × List Report => newRows p.1 p.2.1 p.2.2) Batch C := by
  let input := fst Batch R
  let row := snd Batch R
  let short := admissible_poly.comp (input.fst'.prod row)
  let absent := bool_not.comp (contains input.snd'.fst' row)
  let words := (AutarkyProfile.dedup_poly R).comp (clauses_poly.comp (snd Ns (encPair C Rs)).snd')
  exact filterWithInput (test := fun (p : Names × Rows × List Report) r =>
    admissible p.1 r && !p.2.1.contains r) words (bool_and' short absent)

attribute [local irreducible] newRows in
private theorem apply_reports_poly :
    ComputableInPolyTime (fun p : Names × Rows × List Report => applyReports p.1 p.2.1 p.2.2) Batch S := by
  let rs := (snd Ns (encPair C Rs)).snd'
  let acc := (snd Ns (encPair C Rs)).fst'
  let all := allWithInput (test := fun (_ : Names × Rows × List Report) r => r == some none)
    rs (beq (snd Batch Reply) (const (encOut := Reply) (some none)))
  exact all.ite (acc.prod (const (some true))) ((listAppend' acc new_rows_poly).prod (const none))

attribute [local irreducible] candidate inspect applyReports in
private theorem advance_poly :
    ComputableInPolyTime (fun p : Config × State => advance p.1 p.2) (encPair Q S) S := by
  let input := encPair Q S
  let state := snd Q S
  let opened := candidate_poly.comp (listAppend' (fst Q S).fst' state.fst')
  let body := encPair input (encOption Ns)
  let context := (fst body Ns).fst'
  let job := snd (encPair body Ns) J
  let probe := inspect_poly.comp (((fst (encPair body Ns) J).snd').prod job)
  have assemble : ComputableInPolyTime
      (fun p : ((Config × State) × Option Names) × Names =>
        (p.1.1.1.2.1).map (inspect p.2)) (encPair body Ns) Rs :=
    mapWithInput (f := fun (p : ((Config × State) × Option Names) × Names) j => inspect p.2 j)
      context.fst'.snd'.fst' probe
  let request := context.fst'.snd'.snd'.prod (context.snd'.fst'.prod assemble)
  let decide := apply_reports_poly.comp request
  let unsat := ((fst input (encOption Ns)).snd'.fst').prod (const (encOut := O) (some false))
  let result := optionElimWithInput
    (body := fun (p : (Config × State) × Option Names) a =>
      applyReports p.1.1.2.2 p.1.2.1 (p.1.1.2.1.map (inspect a)))
    (snd input (encOption Ns)) unsat decide
  let tick := optionElimWithInput
    (body := fun (p : Config × State) outcome =>
      outcome.elim (p.2.1,some false) (fun a => applyReports p.1.2.2 p.2.1 (p.1.2.1.map (inspect a))))
    opened state result
  exact ((state.snd'.optionIsSome).ite state tick).of_enc_eq (fun ⟨p,s⟩ => by
    apply congrArg S
    change advance p s = (if s.2.isSome then s else
      (candidate (p.1 ++ s.1)).elim s (fun outcome =>
        outcome.elim (s.1,some false) (fun a => applyReports p.2.2 s.1 (p.2.1.map (inspect a)))))
    unfold advance
    split
    · rfl
    · cases candidate (p.1 ++ s.1) with
      | none => rfl
      | some answer => cases answer <;> rfl)

private theorem catalogue_poly : ComputableInPolyTime catalogue Q C :=
  (shortWords_poly L 3).comp (signed_names_poly.comp (snd C (encPair Js Ns)).snd')

private theorem bound_poly : ComputableInPolyTime bound Q U := by
  let n := unary_mul' (const (encOut := U) 2)
    ((length_list N).comp (snd C (encPair Js Ns)).snd')
  exact unary_add' (const 2) (unary_mul' n
    (unary_add' (const 1) (unary_mul' n (unary_add' (const 1) n))))

private abbrev T := encPair S B

attribute [local irreducible] advance in
private theorem tick_poly : ComputableInPolyTime (fun p : Config × (State × Bool) => tick p.1 p.2)
    (encPair Q T) T := by
  let input := fst Q T
  let state := snd Q T
  let stepped := advance_poly.comp (input.prod state.fst')
  let data := state.fst'.prod stepped
  let next := snd S S
  let packed := next.prod (beq next (fst S S))
  exact state.snd'.ite state (packed.comp data)

attribute [local irreducible] tick catalogue in
theorem close_poly : ComputableInPolyTime close Q S := by
  have rounds : ComputableInPolyTime (fun p : Config => (tick p)^[bound p] (start,false)) Q T := by
    refine iterateWith (par := id) (step := tick) id' bound_poly (const (start,false)) tick_poly
      ((PolyBounded.const 4).mul catalogue_poly.polyBounded_length |>.add (PolyBounded.const 10)) ?_
    intro p n _
    let out := (tick p)^[n] (start,false)
    have valid : validState p out.1 := by
      rw [show out.1 = _ from (tick_simulates p n).1]
      exact iterate_valid p n
    have small := PhaseJoin.AffineObservationRank.Conditioned.Shared.nodup_encoding_le R valid.1 valid.2
    change (C out.1.1).length ≤ (C (catalogue p)).length at small
    have tag : (O out.1.2).length ≤ 3 := by
      cases out.1.2 with
      | none => decide
      | some b => cases b <;> decide
    change (T out).length ≤ _
    simp only [T,S,length_encPair,encBool_apply,List.length_singleton]
    omega
  exact (fst S B).comp rounds

attribute [local irreducible] frame jobs close in
private theorem solve_parts_poly :
    ComputableInPolyTime solveParts (encPair C C) O := by
  let parts := encPair C C
  let boardInput := (fst C C).prod jobs_poly
  let board := PairPorts.frame_poly.comp boardInput
  let input := fst parts C
  let vars := (CNF.computableInPolyTime_distinctVars N).comp input.fst'
  let payload := (snd parts C).prod ((jobs_poly.comp input).prod vars)
  let loop := (snd C O).comp (close_poly.comp payload)
  exact (optionElimWithInput (body := fun (p : Parts) g => (close (config p g)).2)
    board (const none) loop).of_enc_eq (fun p => by
      simp only [solveParts,Function.comp_apply]
      cases frame (p.1,jobs p) <;> rfl)

attribute [local irreducible] partition solveParts in
theorem run_poly : ComputableInPolyTime run C O :=
  (computableInPolyTime_all_length_le 3).ite (solve_parts_poly.comp Regional.partition_poly) (const none)

attribute [local irreducible] run PairPorts.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly run_poly PairPorts.solve_poly

#print axioms close_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback
