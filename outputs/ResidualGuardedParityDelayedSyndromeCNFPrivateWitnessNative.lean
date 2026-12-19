import ResidualGuardedParityDelayedSyndromeCNFPrivateWitness
import ResidualGuardedParityDelayedSyndromeCNFFrontierWidth
import ResidualHornPairNative

/-! Search all original signed target names and compile the pruning pass on the native model. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encTarget := BatchBinary.encLit
private abbrev encSub := encPair encNat encTarget
private abbrev encCheckRow := encPair encSub encRow

private theorem touches_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => touches p.1 p.2)
      (encPair encNat encRow) encBool := by
  let ctx := encPair encNat encRow
  exact anyWithInput (test := fun p l => l.1 == p.1) (snd encNat encRow)
    (beq (snd ctx encTarget).fst' (fst ctx encTarget).fst')

private theorem rename_poly :
    ComputableInPolyTime (fun p : (Nat × Target) × Literal Nat =>
      SignedPropagationSubstitution.rename (substitute p.1.1 p.1.2) p.2)
      (encPair encSub encTarget) encTarget := by
  let ctx := fst encSub encTarget
  let lit := snd encSub encTarget
  have same := beq lit.fst' ctx.fst'
  have image := same.ite ctx.snd' (lit.fst'.prod (const false (encOut := encBool)))
  have sign := image.snd'.ite (bool_not.comp lit.snd') lit.snd'
  exact (image.fst'.prod sign).of_enc_eq (fun p => by
    simp only [SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue,substitute,
      Function.comp_apply,beq_iff_eq]
    split <;> rfl)

private theorem checkRow_poly :
    ComputableInPolyTime (fun p : (Nat × Target) × Clause Nat =>
      !touches p.1.1 p.2 || SignedPropagationSubstitution.tautology
        (p.2.map (SignedPropagationSubstitution.rename (substitute p.1.1 p.1.2))))
      encCheckRow encBool := by
  let src := fst encSub encRow
  let row := snd encSub encRow
  have renamed := mapWithInput
    (f := fun (p : (Nat × Target) × Clause Nat) l =>
      SignedPropagationSubstitution.rename (substitute p.1.1 p.1.2) l)
    row (rename_poly.comp ((fst encCheckRow encTarget).fst'.prod (snd encCheckRow encTarget)))
  have free := bool_not.comp (touches_poly.comp (src.fst'.prod row))
  exact bool_or' free (CanonicalResidual.HornPair.tautology_poly.comp renamed)

private abbrev encCheck := encPair encCNF encSub

theorem checked_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat × Target => checked p.1 p.2.1 p.2.2) encCheck encBool := by
  let context := fst encCheck encRow
  let row := snd encCheck encRow
  let rows : ComputableInPolyTime (fun p : CNF Nat × Nat × Target => p.1) encCheck (encList encRow) :=
    fst encCNF encSub
  exact allWithInput (test := fun (p : CNF Nat × Nat × Target) c =>
    !touches p.2.1 c || SignedPropagationSubstitution.tautology
      (c.map (SignedPropagationSubstitution.rename (substitute p.2.1 p.2.2))))
    rows (checkRow_poly.comp (context.snd'.prod row))

private theorem targets_poly : ComputableInPolyTime targets encNames (encList encTarget) := by
  have pair : ComputableInPolyTime (fun v : Nat => [(v,false),(v,true)]) encNat (encList encTarget) := by
    have no := (id' (encIn := encNat)).prod (const false (encOut := encBool))
    have yes := (id' (encIn := encNat)).prod (const true (encOut := encBool))
    exact cons' no (cons' yes (const []))
  exact (flatten encTarget).comp (map pair)

private abbrev encStep := encPair (encPair encNames encCNF) encNat

private theorem find_poly :
    ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Nat => find p.1.1 p.1.2 p.2)
      encStep (encOption encTarget) := by
  let input := fst encStep encTarget
  let t := snd encStep encTarget
  exact findWithInput (test := fun (p : (List Nat × CNF Nat) × Nat) t => checked p.1.2 p.2 t)
    (targets_poly.comp (fst (encPair encNames encCNF) encNat).fst')
    (checked_poly.comp (input.fst'.snd'.prod (input.snd'.prod t)))

private theorem drop_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => drop p.1 p.2) (encPair encCNF encNat) encCNF := by
  let ctx := encPair encCNF encNat
  let rows : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1) ctx (encList encRow) :=
    fst encCNF encNat
  have result := filterWithInput (test := fun (p : CNF Nat × Nat) c => !touches p.2 c) rows
    (bool_not.comp (touches_poly.comp ((fst ctx encRow).snd'.prod (snd ctx encRow))))
  exact result

private theorem pruneAt_poly :
    ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Nat => pruneAt p.1.1 p.1.2 p.2) encStep encCNF := by
  let f := (fst (encPair encNames encCNF) encNat).snd'
  let v := snd (encPair encNames encCNF) encNat
  exact (optionIsSome find_poly).ite (drop_poly.comp (f.prod v)) f

theorem sweep_poly : ComputableInPolyTime sweep encCNF encCNF := by
  have names := (AutarkyProfile.dedup_poly encNat).comp (CNF.computableInPolyTime_vars encNat)
  exact (foldlWith_spec (step := pruneAt) names names id' pruneAt_poly
    (fun f _ g => g.Sublist f) (fun _ => List.Sublist.refl _)
    (fun _ _ g v _ sub => (pruneAt_sublist _ g v).trans sub)
    PolyBounded.self (fun _ _ _ _ sub => length_encList_sublist encRow sub)).1

def decideAfterSweep (d : Nat) (f : CNF Nat) : Option Bool := decideWithPolyBudget d (sweep f)

theorem decideAfterSweep_poly (d : Nat) : ComputableInPolyTime (decideAfterSweep d) encCNF (encOption encBool) :=
  (decideWithPolyBudget_poly d).comp sweep_poly

theorem decideAfterSweep_exact {d : Nat} {f : CNF Nat} {b : Bool} (ok : decideAfterSweep d f = some b) :
    b = true ↔ f.Satisfiable :=
  (decideWithPolyBudget_exact (f := sweep f) ok).trans (sweep_sat f)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness.sweep_poly
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.PrivateWitness.decideAfterSweep_exact
