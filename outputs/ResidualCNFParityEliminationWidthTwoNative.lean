import ResidualCNFParityEliminationWidthTwo
import ResidualCNFParityEliminationSupportProjectionNative
import PvsNPNativeBridge

/-! Charge the width-two parity encoding on binary inputs and connect it to 3-SAT. -/
namespace CanonicalResidual.ParityElimination.WidthTwo

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor (Assignment)

private abbrev encLit := BatchBinary.encLit
private abbrev encClause := BatchBinary.encRow
private abbrev encIndexed := encPair encClause encUnary
private abbrev encTripleLits := encPair encLit (encPair encLit encLit)

private theorem rootLit_poly : ComputableInPolyTime rootLit encLit encLit :=
  (binary_mul' (const 2) (fst encNat encBool)).prod (snd encNat encBool)

private theorem localName_poly : ComputableInPolyTime localName encUnary encNat :=
  binary_add' (binary_mul' (const 2) unary_to_binary) (const 1)

private theorem single_poly : ComputableInPolyTime single encLit encParityLiteral :=
  (cons' (fst encNat encBool) (const ([] : List Nat))).prod (snd encNat encBool)

private theorem different_poly :
    ComputableInPolyTime (fun p : Literal Nat × Literal Nat => different p.1 p.2)
      (encPair encLit encLit) encParityLiteral := by
  let l := fst encLit encLit
  let r := snd encLit encLit
  let left := cons' l.fst' (const ([] : List Nat))
  let right := cons' r.fst' (const ([] : List Nat))
  exact (supportXor_poly.comp (left.prod right)).prod (bool_not.comp (bool_xor.comp (l.snd'.prod r.snd')))

private theorem triple_poly :
    ComputableInPolyTime (fun p : Nat × Literal Nat × Literal Nat × Literal Nat =>
      triple p.1 p.2.1 p.2.2.1 p.2.2.2) (encPair encUnary encTripleLits) encParityCNF := by
  let roots := snd encUnary encTripleLits
  let x := rootLit_poly.comp roots.fst'
  let y := rootLit_poly.comp roots.snd'.fst'
  let z := rootLit_poly.comp roots.snd'.snd'
  let t := localName_poly.comp (fst encUnary encTripleLits)
  let first := different_poly.comp (x.prod y)
  let second := different_poly.comp (y.prod (t.prod (const true)))
  let third := single_poly.comp (t.prod (const false))
  let fourth := single_poly.comp z
  exact cons' (cons' first (cons' second (const ([] : List ParityLiteral))))
    (cons' (cons' third (cons' fourth (const ([] : List ParityLiteral)))) (const ([] : ParityCNF)))

private theorem literalAt_poly (i : Nat) :
    ComputableInPolyTime (fun p : Clause Nat × Nat => p.1[i]?.getD (0,false)) encIndexed encLit := by
  simpa only [List.getD_eq_getElem?_getD] using
    listGetDWithInput (fst encClause encUnary) (const (encOut := encUnary) i) ((0,false) : Literal Nat)

set_option maxHeartbeats 1000000 in
private theorem emit_poly : ComputableInPolyTime emit encIndexed encParityCNF := by
  let row := fst encClause encUnary
  let i := snd encClause encUnary
  have three := decide_eq' ((length_list encLit).comp row) (const 3)
  have args := i.prod ((literalAt_poly 0).prod ((literalAt_poly 1).prod (literalAt_poly 2)))
  have plain := (map (single_poly.comp rootLit_poly)).comp row
  exact (three.ite (triple_poly.comp args) (cons' plain (const ([] : ParityCNF)))).of_enc_eq
    (fun p => by by_cases h : p.1.length = 3 <;> simp [emit, h, Function.comp_def])

theorem encode_poly : ComputableInPolyTime encode encCNF encParityCNF :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => emit p) (zipIdx encClause)
    (emit_poly.comp (snd encCNF encIndexed))

private def short (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

private theorem short_iff (f : CNF Nat) : short f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by
  simp [short, List.all_eq_true]

private theorem short_poly : ComputableInPolyTime short encCNF encBool := by
  unfold short
  exact allWithInput (test := fun (_ : CNF Nat) (row : Clause Nat) => decide (row.length ≤ 3))
    (id' (encIn := encCNF)) (unary_le' ((length_list encLit).comp (snd encCNF encClause)) (const 3))

def reduceThree (f : CNF Nat) : ParityCNF := if short f then encode f else [[]]

theorem reduceThree_poly : ComputableInPolyTime reduceThree encCNF encParityCNF :=
  short_poly.ite encode_poly (const [[]])

theorem reduceThree_shape (f : CNF Nat) : Shape (reduceThree f) := by
  by_cases h : short f = true
  · simpa only [reduceThree, ite_eq_left h] using encode_shape f ((short_iff f).mp h)
  · simp [reduceThree, h, Shape]

theorem reduceThree_sat (f : CNF Nat) :
    (∃ a : Assignment, parityEval (reduceThree f) a = true) ↔ f ∈ ThreeSAT := by
  change _ ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
  by_cases h : short f = true
  · rw [reduceThree, ite_eq_left h, encode_sat, and_iff_right ((short_iff f).mp h)]
  · have wide : ¬ ∀ c ∈ f, c.length ≤ 3 := fun width => h ((short_iff f).mpr width)
    simp [reduceThree, h, wide, parityEval]

def WidthTwoSAT : Set ParityCNF := {f | Shape f ∧ ∃ a : Assignment, parityEval f a = true}

theorem widthTwoSAT_hard : NPHard encParityCNF WidthTwoSAT :=
  ThreeSAT_npHard.trans ⟨reduceThree, reduceThree_poly, fun f =>
    (reduceThree_sat f).symm.trans (and_iff_right (reduceThree_shape f)).symm⟩

theorem P_eq_NP_of_widthTwo_decider (ask : ParityCNF → Bool)
    (native : ComputableInPolyTime ask encParityCNF encBool)
    (exactOnShape : ∀ f, Shape f → (ask f = true ↔ ∃ a : Assignment, parityEval f a = true))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduceThree) (native.comp reduceThree_poly)
    (fun f => (exactOnShape _ (reduceThree_shape f)).trans (reduceThree_sat f)) enc

end CanonicalResidual.ParityElimination.WidthTwo

#print axioms CanonicalResidual.ParityElimination.WidthTwo.reduceThree_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.widthTwoSAT_hard
#print axioms CanonicalResidual.ParityElimination.WidthTwo.P_eq_NP_of_widthTwo_decider
