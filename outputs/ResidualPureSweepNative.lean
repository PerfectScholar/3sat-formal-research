import ResidualPureSweep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! A fixed polynomial native bound for all pure-literal sweeps. -/
namespace CanonicalResidual.PureSweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

theorem contains_poly :
    ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.1.contains p.2)
      (encPair encRow encLit) encBool := by
  let input := encPair encRow encLit
  have eq : ComputableInPolyTime (fun p : (Clause Nat × Literal Nat) × Literal Nat => p.1.2 == p.2)
      (encPair input encLit) encBool :=
    beq (fst input encLit).snd' (snd input encLit)
  have h := anyWithInput (test := fun (q : Clause Nat × Literal Nat) l => q.2 == l)
    (fst encRow encLit) eq
  exact h.of_enc_eq fun p => congrArg encBool (List.contains_eq_any_beq (l := p.1) (a := p.2))

private theorem occurs_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => occurs p.1 p.2)
      (encPair encCNF encLit) encBool := by
  let input := encPair encCNF encLit
  have read := (snd input encRow).prod (fst input encRow).snd'
  exact anyWithInput (fst encCNF encLit) (contains_poly.comp read)

private theorem keep_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => keep p.1 p.2)
      (encPair encCNF encRow) encBool := by
  let input := encPair encCNF encRow
  have opposite : ComputableInPolyTime (fun l : Literal Nat => (l.1,!l.2)) encLit encLit := by fun_prop
  have args := (fst input encLit).fst'.prod (opposite.comp (snd input encLit))
  exact allWithInput (snd encCNF encRow) (occurs_poly.comp args)

theorem sweep_poly : ComputableInPolyTime sweep encCNF encCNF := by
  change ComputableInPolyTime _ encCNF (encList encRow)
  exact filterWithInput id' keep_poly

private theorem sweep_size (f : CNF Nat) : (encCNF (sweep f)).length ≤ (encCNF f).length :=
  length_encList_sublist encRow (sweep_sublist f)

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  have rounds : ComputableInPolyTime (fun f : CNF Nat => f.length+1) encCNF encUnary := by fun_prop
  exact (iterate_spec rounds id' sweep_poly
    (fun f _ s => (encCNF s).length ≤ (encCNF f).length)
    (fun _ => le_rfl)
    (fun _ _ s _ h => (sweep_size s).trans h)
    (size := fun f => (encCNF f).length)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem prepared_lookahead_poly :
    ComputableInPolyTime (fun f => BinaryLookahead.tryLook (prepare f)) encCNF (encOption encBool) := by
  have h := BinaryLookahead.tryLook_poly.comp prepare_poly
  exact h.of_enc_eq fun _ => rfl

end CanonicalResidual.PureSweep

#print axioms CanonicalResidual.PureSweep.prepare_poly
#print axioms CanonicalResidual.PureSweep.prepared_lookahead_poly
