import ResidualSignedAttachments
import ResidualUniqueAutarky
import ResidualPivotChainClosureNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Reduce binary ThreeSAT to duplicate-free, balanced joint fixed points. -/
namespace CanonicalResidual.SignedAttachments

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (DistinctThree)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

private theorem sourceName_poly : ComputableInPolyTime sourceName encNat encNat :=
  binary_add' (binary_mul' (const 6) id') (const 5)

private theorem block_poly : ComputableInPolyTime block encNat encCNF := by
  let templateNat := template.relabel Fin.val
  let input := encPair encNat encRow
  let pair := encPair input encLit
  let original := (fst input encLit).fst'
  let literal := snd input encLit
  have rename : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat =>
      (6*p.1.1+p.2.1,p.2.2)) pair encLit :=
    (binary_add' (binary_mul' (const 6) original) literal.fst').prod literal.snd'
  have row : ComputableInPolyTime (fun p : Nat × Clause Nat =>
      p.2.map fun l => (6*p.1+l.1,l.2)) input encRow :=
    mapWithInput (f := fun p l => (6*p.1+l.1,l.2)) (snd encNat encRow) rename
  have result := mapWithInput (f := fun v r => r.map (fun l => (6*v+l.1,l.2)))
    (const (encIn := encNat) (encOut := encCNF) templateNat) row
  exact result.of_enc_eq (fun _ => rfl)

theorem attach_poly : ComputableInPolyTime attach encCNF encCNF := by
  have base := CNF.computableInPolyTime_relabel sourceName_poly
  have distinct := CNF.computableInPolyTime_distinctVars encNat
  have added := flatMapWithInput (f := fun (_ : CNF Nat) v => block v) distinct
    (block_poly.comp (snd encCNF encNat))
  exact (AutarkyProfile.dedup_poly encRow).comp (listAppend' base added)

abbrev BalancedInput :=
  {f : CNF Nat // DistinctThree f ∧ f.Nodup ∧
    (∀ v ∈ f.vars, ∀ b, 2 ≤ (BoundedPivot.signedRows f v b).length) ∧ PivotChainClosure.fixed f}

def encBalanced : BalancedInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans encCNF

def reduce (f : CNF Nat) : BalancedInput :=
  let g := SupportBlindReduction.reduceThreeSAT f
  let shape := SupportBlindReduction.reduceThreeSAT_shape f
  ⟨attach g, attach_distinct shape, attach_nodup g, (fun _ used b => attach_count g used b),
    fixed_of_shape shape⟩

theorem reduce_poly : ComputableInPolyTime reduce encCNF encBalanced :=
  (attach_poly.comp SupportBlindReduction.reduceThreeSAT_poly).of_enc_eq (fun _ => rfl)

theorem reduce_correct (f : CNF Nat) : (reduce f).1.Satisfiable ↔ f ∈ ThreeSAT := by
  change (attach (SupportBlindReduction.reduceThreeSAT f)).Satisfiable ↔ f ∈ ThreeSAT
  rw [attach_sat, SupportBlindReduction.reduceThreeSAT_correct]
  exact (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)).symm

theorem P_eq_NP_of_balanced_solver (solver : BalancedInput → Bool)
    (native : ComputableInPolyTime solver encBalanced encBool)
    (correct : ∀ f, solver f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ reduce)
    (native.comp reduce_poly) (fun f => (correct _).trans (reduce_correct f)) enc

end CanonicalResidual.SignedAttachments

#print axioms CanonicalResidual.SignedAttachments.attach_poly
#print axioms CanonicalResidual.SignedAttachments.reduce_poly
#print axioms CanonicalResidual.SignedAttachments.reduce_correct
#print axioms CanonicalResidual.SignedAttachments.P_eq_NP_of_balanced_solver
