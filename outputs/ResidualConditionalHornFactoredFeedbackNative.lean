import ResidualConditionalHornFactoredFeedback
import ResidualConditionalHornFactoredBlockersNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (signedNames signedNames_mem)
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2100000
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
private abbrev Batch := encPair Ns (encPair C Rs)
private abbrev T := encPair S B

attribute [local irreducible] external in
private theorem available_poly :
    ComputableInPolyTime (fun p : Config × Names => available p.1 p.2) (encPair Q Ns) Ns := by
  let input := encPair Q Ns
  let data := fst input N
  let v := external_poly.comp (snd input N)
  exact filterWithInput (test := fun (p : Config × Names) n => p.2.contains (external n))
    (fst Q Ns).snd'.snd' (contains data.snd' v)

private theorem admissible_poly :
    ComputableInPolyTime (fun p : Names × Row => admissible p.1 p.2) (encPair Ns R) B := by
  let input := encPair Ns R
  let item := snd input L
  let names := (fst input L).fst'
  let thin := unary_le' ((length_list L).comp (snd Ns R)) ((length_list N).comp (fst Ns R))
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

attribute [local irreducible] admissible in
private theorem fresh_rows_poly :
    ComputableInPolyTime (fun p : Names × Rows × List Report => freshRows p.1 p.2.1 p.2.2) Batch C := by
  let input := fst Batch R
  let row := snd Batch R
  let short := admissible_poly.comp (input.fst'.prod row)
  let absent := bool_not.comp (contains input.snd'.fst' row)
  let words := (AutarkyProfile.dedup_poly R).comp (clauses_poly.comp (snd Ns (encPair C Rs)).snd')
  exact filterWithInput (test := fun (p : Names × Rows × List Report) r =>
    admissible p.1 r && !p.2.1.contains r) words (bool_and' short absent)

attribute [local irreducible] freshRows in
private theorem apply_reports_poly :
    ComputableInPolyTime (fun p : Names × Rows × List Report => applyReports p.1 p.2.1 p.2.2) Batch S := by
  let rs := (snd Ns (encPair C Rs)).snd'
  let old := (snd Ns (encPair C Rs)).fst'
  let all := allWithInput (test := fun (_ : Names × Rows × List Report) r => r == some none)
    rs (beq (snd Batch Reply) (const (encOut := Reply) (some none)))
  exact all.ite (old.prod (const (some true))) ((listAppend' old fresh_rows_poly).prod (const none))

attribute [local irreducible] Feedback.candidate pack available Feedback.inspect applyReports in
private theorem advance_poly :
    ComputableInPolyTime (fun p : Config × State => advance p.1 p.2) (encPair Q S) S := by
  let input := encPair Q S
  let state := snd Q S
  let opened := Feedback.candidate_poly.comp (pack_poly.comp (listAppend' (fst Q S).fst' state.fst'))
  let body := encPair input (encOption Ns)
  let model := snd body Ns
  let ctx := (fst body Ns).fst'
  let data := encPair body Ns
  let configured := available_poly.comp (ctx.fst'.prod model)
  let j := snd data J
  let inspect := Feedback.inspect_poly.comp ((configured.comp (fst data J)).prod j)
  have reports : ComputableInPolyTime (fun p : ((Config × State) × Option Names) × Names =>
      p.1.1.1.2.1.map (Feedback.inspect (available p.1.1.1 p.2))) data Rs :=
    mapWithInput (f := fun (p : ((Config × State) × Option Names) × Names) j =>
      Feedback.inspect (available p.1.1.1 p.2) j) ctx.fst'.snd'.fst' inspect
  let request := ctx.fst'.snd'.snd'.prod (ctx.snd'.fst'.prod reports)
  let decide := apply_reports_poly.comp request
  let unsat := ((fst input (encOption Ns)).snd'.fst').prod (const (encOut := O) (some false))
  let result := optionElimWithInput
    (body := fun (p : (Config × State) × Option Names) a =>
      applyReports p.1.1.2.2 p.1.2.1 (p.1.1.2.1.map (Feedback.inspect (available p.1.1 a))))
    (snd input (encOption Ns)) unsat decide
  let update := optionElimWithInput
    (body := fun (p : Config × State) outcome =>
      outcome.elim (p.2.1,some false)
        (fun a => applyReports p.1.2.2 p.2.1 (p.1.2.1.map (Feedback.inspect (available p.1 a)))))
    opened state result
  exact ((state.snd'.optionIsSome).ite state update).of_enc_eq (fun ⟨p,s⟩ => by
    apply congrArg S
    change advance p s = (if s.2.isSome then s else
      (propose p s).elim s (fun outcome => outcome.elim (s.1,some false)
        (fun a => applyReports p.2.2 s.1 (p.2.1.map (Feedback.inspect (available p a))))))
    unfold advance
    split
    · rfl
    · cases propose p s with
      | none => rfl
      | some answer => cases answer <;> rfl)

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

private theorem job_length_poly : ComputableInPolyTime (fun p : Config => p.2.1.length) Q U :=
  (length_list J).comp (snd C (encPair Js Ns)).fst'

private theorem name_length_poly : ComputableInPolyTime (fun p : Config => p.2.2.length) Q U :=
  (length_list N).comp (snd C (encPair Js Ns)).snd'

private theorem budget_poly : ComputableInPolyTime budget Q U :=
  unary_add' (unary_add' (unary_add' ((length_list R).comp (fst C (encPair Js Ns)))
    job_length_poly) name_length_poly) (const 1)

private def capacity (p : Config) : Nat :=
  let litSize := (R (ConsequenceClosure.signedNames p.2.2)).length
  let rowSize := p.2.2.length * (2 * litSize + 1)
  4 * (budget p * p.2.1.length * (2 * rowSize + 1)) + 10

private theorem capacity_poly : PolyBounded (fun p : Config => (Q p).length) capacity := by
  have alphabet := Feedback.signed_names_poly.comp (snd C (encPair Js Ns)).snd'
  have n : PolyBounded (fun p : Config => (Q p).length) (fun p => p.2.2.length) := by
    simpa [encUnary_apply] using name_length_poly.polyBounded_length
  have j : PolyBounded (fun p : Config => (Q p).length) (fun p => p.2.1.length) := by
    simpa [encUnary_apply] using job_length_poly.polyBounded_length
  have rounds : PolyBounded (fun p : Config => (Q p).length) budget := by
    simpa [encUnary_apply] using budget_poly.polyBounded_length
  have row := n.mul (((PolyBounded.const 2).mul alphabet.polyBounded_length).add (PolyBounded.const 1))
  exact ((PolyBounded.const 4).mul ((rounds.mul j).mul
    (((PolyBounded.const 2).mul row).add (PolyBounded.const 1)))).add (PolyBounded.const 10)

private theorem tick_size (p : Config) (i : Nat) (within : i ≤ budget p) :
    (T ((tick p)^[i] (start,false))).length ≤ capacity p := by
  let out := (tick p)^[i] (start,false)
  have shape := iteration_bounds p i
  let alphabet := ConsequenceClosure.signedNames p.2.2
  let rowSize := p.2.2.length * (2 * (R alphabet).length + 1)
  have one (r : Row) (used : r ∈ out.1.1) : (R r).length ≤ rowSize := by
    have spec := shape.2 r used
    have bits (l : Lit) (live : l ∈ r) : (L l).length ≤ (R alphabet).length :=
      length_le_encList_of_mem L (signedNames_mem.mpr (spec.2 l live))
    exact (length_encList_le L r bits).trans (Nat.mul_le_mul_right _ spec.1)
  have saved : (C out.1.1).length ≤ budget p * p.2.1.length * (2 * rowSize + 1) := by
    exact (length_encList_le R out.1.1 one).trans
      (Nat.mul_le_mul_right _ (shape.1.trans (Nat.mul_le_mul_right _ within)))
  have tag : (O out.1.2).length ≤ 3 := by
    cases out.1.2 with
    | none => decide
    | some b => cases b <;> decide
  change (T out).length ≤ 4 * (budget p * p.2.1.length * (2 * rowSize + 1)) + 10
  simp only [T,S,length_encPair,encBool_apply,List.length_singleton]
  omega

attribute [local irreducible] tick in
theorem close_poly : ComputableInPolyTime close Q S := by
  have rounds := iterateWith (par := id) (step := tick) id' budget_poly (const (start,false)) tick_poly
    capacity_poly tick_size
  exact (fst S B).comp rounds

attribute [local irreducible] frame jobs close in
private theorem solve_parts_poly : ComputableInPolyTime solveParts (encPair C C) O := by
  let parts := encPair C C
  let board := PairPorts.frame_poly.comp ((fst C C).prod jobs_poly)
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

attribute [local irreducible] run Feedback.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly run_poly Feedback.solve_poly

#print axioms close_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored
