import ResidualNAEPairFree
import ResidualUniqueAutarky

/-! Checking the obstruction and reducing to it both run in native polynomial time. -/
namespace CanonicalResidual.NAEChain.Rewrite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

private theorem negate_poly : ComputableInPolyTime NAEChain.negate encLit encLit := by
  unfold NAEChain.negate
  exact (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem shortPair_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => shortPair p.1 p.2)
      (encPair encRow encRow) encBool := by
  have union := listAppend' (fst encRow encRow)
    ((ComputableInPolyTime.map negate_poly).comp (snd encRow encRow))
  have compact := (AutarkyProfile.dedup_poly encLit).comp union
  have length : ComputableInPolyTime (fun r : Clause Nat => r.length) encRow encUnary := by fun_prop
  exact unary_le' (length.comp compact) (const 3)

theorem pairPresent_poly : ComputableInPolyTime pairPresent encCNF encBool := by
  have test : ComputableInPolyTime
      (fun p : (CNF Nat × Clause Nat) × Clause Nat => shortPair p.1.2 p.2)
      (encPair (encPair encCNF encRow) encRow) encBool :=
    shortPair_poly.comp ((fst (encPair encCNF encRow) encRow).snd'.prod (snd _ _))
  have inner :
      ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.any (shortPair p.2))
        (encPair encCNF encRow) encBool :=
    anyWithInput (test := fun p d => shortPair p.2 d) (fst encCNF encRow) test
  exact anyWithInput (test := fun f c => f.any (shortPair c)) id' inner

abbrev PairFreeInput := {f : CNF Nat // (∀ r ∈ f, r.length ≤ 3) ∧ TernaryPairFree f}

def encPairFreeInput : PairFreeInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans encCNF

def reducePairFree (f : CNF Nat) : PairFreeInput :=
  ⟨SupportBlindReduction.reduceThreeSAT f,
   (fun r hr => le_of_eq ((SupportBlindReduction.reduceThreeSAT_shape f).1 r hr).1),
   pairFree_of_distinct (SupportBlindReduction.reduceThreeSAT_shape f)⟩

theorem reducePairFree_poly : ComputableInPolyTime reducePairFree encCNF encPairFreeInput :=
  SupportBlindReduction.reduceThreeSAT_poly.of_enc_eq (fun _ => rfl)

theorem reducePairFree_correct (f : CNF Nat) : (reducePairFree f).1.Satisfiable ↔ f ∈ ThreeSAT := by
  rw [SupportBlindReduction.reduceThreeSAT_correct]
  exact (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)).symm

theorem reducePairFree_fixed (f : CNF Nat) : prepare (reducePairFree f).1 = (reducePairFree f).1 :=
  prepare_eq_of_pairFree (reducePairFree f).2.2

theorem P_eq_NP_of_pairFree_solver (ask : PairFreeInput → Bool)
    (native : ComputableInPolyTime ask encPairFreeInput encBool)
    (correct : ∀ f, ask f = true ↔ f.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reducePairFree)
    (native.comp reducePairFree_poly) (fun f => (correct _).trans (reducePairFree_correct f)) enc

end CanonicalResidual.NAEChain.Rewrite

#print axioms CanonicalResidual.NAEChain.Rewrite.pairPresent_poly
#print axioms CanonicalResidual.NAEChain.Rewrite.reducePairFree_poly
#print axioms CanonicalResidual.NAEChain.Rewrite.reducePairFree_correct
#print axioms CanonicalResidual.NAEChain.Rewrite.reducePairFree_fixed
#print axioms CanonicalResidual.NAEChain.Rewrite.P_eq_NP_of_pairFree_solver
