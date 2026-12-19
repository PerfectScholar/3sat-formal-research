import LogScopePadding

/-! Compile the adaptive padding with its parameter encoded in unary. -/
namespace ScopePadding

open Cslib Cslib.Complexity Cslib.Logic.PL SupportBlindReduction Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev encLit := encPair encNat encBool
private abbrev encCl := encList encLit

private theorem size_unary : ComputableInPolyTime fenceSize encUnary encUnary :=
  unary_add' id' (const 10)

private theorem rename_pair :
    ComputableInPolyTime (fun p : Nat × Nat => renamed p.1 p.2) (encPair encUnary encNat) encNat :=
  binary_add' (unary_to_binary.comp (size_unary.comp (fst encUnary encNat))) (snd encUnary encNat)

private theorem copy_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.relabel (renamed p.1))
      (encPair encUnary encCNF) encCNF := by
  have lit : ComputableInPolyTime (fun p : Nat × Literal Nat => (renamed p.1 p.2.1, p.2.2))
      (encPair encUnary encLit) encLit :=
    (rename_pair.comp ((fst encUnary encLit).prod (snd encUnary encLit).fst')).prod
      (snd encUnary encLit).snd'
  have clause : ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (renamed p.1))
      (encPair encUnary encCl) encCl :=
    mapWith (f := fun p : Nat × Literal Nat => (renamed p.1 p.2.1, p.2.2)) lit
      (fst encUnary encCl) (snd encUnary encCl)
  exact mapWith (f := fun p : Nat × Clause Nat => p.2.relabel (renamed p.1)) clause
    (fst encUnary encCNF) (snd encUnary encCNF)

private theorem triple_poly :
    ComputableInPolyTime (fun p : Nat × Nat => triple p.1 p.2) (encPair encNat encNat) encCl := by
  unfold triple
  fun_prop

private theorem rowEntry_poly :
    ComputableInPolyTime (fun p : Nat × Nat => triple (p.2 + 1) p.1)
      (encPair encNat encUnary) encCl := by
  have next := (unary_to_binary.comp unary_succ).comp (snd encNat encUnary)
  have program := triple_poly.comp (next.prod (fst encNat encUnary))
  exact program.of_enc_eq (fun _ => rfl)

private theorem rowIndices_poly :
    ComputableInPolyTime (fun p : Nat × Nat => List.range p.1)
      (encPair encUnary encNat) (encList encUnary) :=
  ComputableInPolyTime.range.comp (fst encUnary encNat)

private theorem rows_poly :
    ComputableInPolyTime (fun p : Nat × Nat => (List.range p.1).map fun i => triple (i + 1) p.2)
      (encPair encUnary encNat) (encList encCl) := by
  have program := mapWith rowEntry_poly (snd encUnary encNat) rowIndices_poly
  exact program.of_enc_eq (fun _ => rfl)

private theorem spokes_pair :
    ComputableInPolyTime (fun p : Nat × Nat => spokes p.1 p.2)
      (encPair encUnary encNat) encCNF :=
  rows_poly.comp ((unary_sub' (size_unary.comp (fst encUnary encNat)) (const 1)).prod rename_pair)

private theorem fence_poly : ComputableInPolyTime fence encUnary encCNF := by
  have row : ComputableInPolyTime (fun b : Nat => (List.range (b - 1)).map fun i => triple (i + 1) b)
      encUnary encCNF :=
    rows_poly.comp ((unary_sub' id' (const 1)).prod unary_to_binary)
  exact flatMapWithInput (f := fun _ b => (List.range (b - 1)).map fun i => triple (i + 1) b)
    (range.comp size_unary) (row.comp (snd encUnary encUnary))

theorem pad_uniform_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => pad p.1 p.2) (encPair encUnary encCNF) encCNF := by
  have vars : ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.distinctVars)
      (encPair encUnary encCNF) (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).comp (snd encUnary encCNF)
  have links : ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.distinctVars.flatMap (spokes p.1))
      (encPair encUnary encCNF) encCNF :=
    flatMapWith (f := fun p : Nat × Nat => spokes p.1 p.2) spokes_pair (fst encUnary encCNF) vars
  exact listAppend' (listAppend' copy_poly links) (fence_poly.comp (fst encUnary encCNF))

theorem logPad_poly : ComputableInPolyTime logPad encCNF encCNF := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length + 16) encCNF encUnary :=
    unary_add' (length_list encCl) (const 16)
  exact pad_uniform_poly.comp (count.prod id')

theorem logReduce_poly : ComputableInPolyTime logReduce encCNF encCNF :=
  logPad_poly.comp reduceThreeSAT_poly

def LogJointFixedSAT : Set (CNF Nat) := {f | LogJointFixed f ∧ f.Satisfiable}

theorem log_fixed_npHard : NPHard encCNF LogJointFixedSAT := by
  have reduction : PolyTimeReducible encCNF encCNF ThreeSAT LogJointFixedSAT := by
    refine ⟨logReduce, logReduce_poly, fun f => ?_⟩
    exact ⟨fun mem => ⟨logReduce_fixed f, (logReduce_correct f).mpr mem⟩,
      fun mem => (logReduce_correct f).mp mem.2⟩
  exact ThreeSAT_npHard.trans reduction

abbrev LogFixedInput := {f : CNF Nat // LogJointFixed f}

def encLogFixed : LogFixedInput ↪ List Bool :=
  (Function.Embedding.subtype LogJointFixed).trans encCNF

theorem P_eq_NP_of_log_fixed_solver (solver : LogFixedInput → Bool)
    (runtime : ComputableInPolyTime solver encLogFixed encBool)
    (correct : ∀ x, solver x = true ↔ x.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let toFixed (f : CNF Nat) : LogFixedInput := ⟨logReduce f, logReduce_fixed f⟩
  have steps : ComputableInPolyTime toFixed encCNF encLogFixed :=
    logReduce_poly.of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ toFixed)
    (runtime.comp steps) _ enc
  intro f
  exact (correct (toFixed f)).trans (logReduce_correct f)

end ScopePadding

#print axioms ScopePadding.pad_uniform_poly
#print axioms ScopePadding.logReduce_poly
#print axioms ScopePadding.log_fixed_npHard
#print axioms ScopePadding.P_eq_NP_of_log_fixed_solver
