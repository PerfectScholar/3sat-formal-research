import ResidualCNFParityEliminationIsolatedTriangles
import ResidualCNFParityEliminationSupportProjectionNative
import ResidualGuardedParityStreamsNativeBarrier

/-! Certify the binary cost of putting all nontrivial support cycles into private triangles. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)
open PhaseJoin.AffinePropagationBarrier (admissible_poly)
open PhaseJoin.GuardedParityPath.Cut.Streams.Barrier (prepare prepare_exact prepare_valid)

private abbrev encLit := BatchBinary.encLit
private abbrev encClause := BatchBinary.encRow
private abbrev encIndexed := encPair encClause encUnary
private abbrev encTripleLits := encPair encLit (encPair encLit encLit)

private theorem single_poly : ComputableInPolyTime single encLit encParityLiteral := by
  let name := binary_mul' (const 4) (fst encNat encBool)
  exact (cons' name (const ([] : List Nat))).prod (snd encNat encBool)

private theorem port_poly (slot : Nat) :
    ComputableInPolyTime (fun i => port i slot) encUnary encNat :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const slot)

private theorem triple_poly :
    ComputableInPolyTime (fun p : Nat × Literal Nat × Literal Nat × Literal Nat =>
      triple p.1 p.2.1 p.2.2.1 p.2.2.2) (encPair encUnary encTripleLits) encParityCNF := by
  let args := snd encUnary encTripleLits
  let i := fst encUnary encTripleLits
  let emptyNames := const (encIn := encPair encUnary encTripleLits) (encOut := encSupportNames) ([] : List Nat)
  let emptyRow := const (encIn := encPair encUnary encTripleLits) (encOut := encParityRow) ([] : List ParityLiteral)
  let emit (s t : Nat) := (cons' ((port_poly s).comp i) (cons' ((port_poly t).comp i) emptyNames)).prod
    (const (encOut := encBool) true)
  let x := cons' (single_poly.comp args.fst') (cons' (emit 1 2) emptyRow)
  let y := cons' (single_poly.comp args.snd'.fst') (cons' (emit 2 3) emptyRow)
  let z := cons' (single_poly.comp args.snd'.snd') (cons' (emit 1 3) emptyRow)
  exact cons' x (cons' y (cons' z (const ([] : ParityCNF))))

private theorem literalAt_poly (i : Nat) :
    ComputableInPolyTime (fun p : Clause Nat × Nat => p.1[i]?.getD (0,false)) encIndexed encLit := by
  simpa only [List.getD_eq_getElem?_getD] using
    listGetDWithInput (fst encClause encUnary) (const (encOut := encUnary) i) ((0,false) : Literal Nat)

set_option maxHeartbeats 1000000 in
private theorem emit_poly : ComputableInPolyTime emit encIndexed encParityCNF := by
  let row := fst encClause encUnary
  let i := snd encClause encUnary
  have three := decide_eq' ((length_list encLit).comp row) (const 3)
  have head := i.prod ((literalAt_poly 0).prod ((literalAt_poly 1).prod (literalAt_poly 2)))
  have yes := triple_poly.comp head
  have plain := (map single_poly).comp row
  exact (three.ite yes (cons' plain (const ([] : ParityCNF)))).of_enc_eq
    (fun p => by by_cases h : p.1.length = 3 <;> simp [emit,h])

theorem encode_poly : ComputableInPolyTime encode encCNF encParityCNF :=
  flatMapWithInput (f := fun (_ : CNF Nat) (p : Clause Nat × Nat) => emit p) (zipIdx encClause)
    (emit_poly.comp (snd encCNF encIndexed))

private theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF :=
  admissible_poly.ite id' (const ([[(0,true)],[(0,false)]] : CNF Nat))

def reduceThree (f : CNF Nat) : ParityCNF := encode (prepare f)

theorem reduceThree_poly : ComputableInPolyTime reduceThree encCNF encParityCNF := encode_poly.comp prepare_poly

theorem reduceThree_shape (f : CNF Nat) : Shape (reduceThree f) :=
  encode_shape _ (fun c used => (prepare_valid f c used).2)

theorem reduceThree_scope (f : CNF Nat) : IsolatedSupports (reduceThree f) := encode_scope _

theorem reduceThree_sat (f : CNF Nat) : (∃ a : Assignment, parityEval (reduceThree f) a = true) ↔ f ∈ ThreeSAT :=
  (encode_sat _).trans (prepare_exact f)

def IsolatedSAT : Set ParityCNF := {f | Shape f ∧ IsolatedSupports f ∧ ∃ a : Assignment, parityEval f a = true}

theorem isolatedSAT_hard : NPHard encParityCNF IsolatedSAT :=
  ThreeSAT_npHard.trans ⟨reduceThree,reduceThree_poly,fun f =>
    ⟨fun h => ⟨reduceThree_shape f,reduceThree_scope f,(reduceThree_sat f).mpr h⟩,
      fun h => (reduceThree_sat f).mp h.2.2⟩⟩

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.reduceThree_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.isolatedSAT_hard
