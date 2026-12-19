import ResidualCNFParityEliminationIsolatedTrianglesMergeNative

/-! Verify the total bit cost of decoding, checking, and solving residual inputs. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encClause := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit

private theorem readImage_poly : ComputableInPolyTime readImage encNat encNat := by
  have shift := binary_shiftRight' (binary_sub' (id' (encIn := encNat)) (const 6)) (const (encOut := encNat) 3)
  exact shift.of_enc_eq (fun n => by simp [readImage,Nat.shiftRight_eq_div_pow])

private theorem readTest_poly : ComputableInPolyTime (readTest readImage) encParityLiteral encClause := by
  let names := fst encSupportNames encBool
  let sign := snd encSupportNames encBool
  have one := decide_eq' ((length_list encNat).comp names) (const 1)
  have head := listHeadDWithInput names (const (0 : Nat))
  have code := (readImage_poly.comp head).prod sign
  exact (one.ite (cons' code (const ([] : Clause Nat))) (const ([] : Clause Nat))).of_enc_eq
    (fun l => by by_cases h : l.1.length = 1 <;> simp [readTest,h])

private theorem observe_poly : ComputableInPolyTime (observe readImage) encParityRow encObservedRow := by
  let pick := snd encParityRow encParityLiteral
  have isPair := decide_eq' ((length_list encNat).comp pick.fst') (const 2)
  have scan := anyWithInput (test := fun (_ : List ParityLiteral) l => decide (l.1.length = 2))
    (id' (encIn := encParityRow)) isPair
  have tagged : ComputableInPolyTime (fun r : List ParityLiteral => r.any fun l => l.1.length == 2) encParityRow encBool :=
    scan.of_enc_eq (fun _ => by
      apply congrArg encBool
      apply List.any_congr rfl
      intro l
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq])
  have read := flatMapWithInput (f := fun (_ : List ParityLiteral) l => readTest readImage l)
    (id' (encIn := encParityRow)) (readTest_poly.comp pick)
  exact tagged.prod read

theorem decodeImage_poly : ComputableInPolyTime decodeImage encParityCNF encCNF :=
  merge_poly.comp (map observe_poly)

def sourceWidthCheck (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

theorem sourceWidthCheck_exact (f : CNF Nat) : sourceWidthCheck f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [sourceWidthCheck,List.all_eq_true]

theorem sourceWidthCheck_poly : ComputableInPolyTime sourceWidthCheck encCNF encBool :=
  allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3)) (id' (encIn := encCNF))
    (unary_le' ((length_list encLit).comp (snd encCNF encClause)) (const 3))

def sourceCapCheck (f : CNF Nat) : Bool := f.vars.all fun v => decide (f.vars.count v ≤ 2)

theorem sourceCapCheck_exact (f : CNF Nat) : sourceCapCheck f = true ↔ ∀ v, f.vars.count v ≤ 2 := by
  simp only [sourceCapCheck,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro checks v
    by_cases used : v ∈ f.vars
    · exact checks v used
    · simp only [List.count_eq_zero.mpr used,Nat.zero_le]
  · exact fun checks v _ => checks v

theorem sourceCapCheck_poly : ComputableInPolyTime sourceCapCheck encCNF encBool := by
  have names := CNF.computableInPolyTime_vars encNat
  have count := countWithInput (names.comp (fst encCNF encNat)) (snd encCNF encNat)
  have small := unary_le' count (const 2)
  exact allWithInput (test := fun (f : CNF Nat) (v : Nat) => decide (f.vars.count v ≤ 2)) names small

theorem checkDecoded_poly : ComputableInPolyTime (fun p : ParityCNF × CNF Nat => checkDecoded p.1 p.2)
    (encPair encParityCNF encCNF) encBool := by
  let given := fst encParityCNF encCNF
  let source := snd encParityCNF encCNF
  have compiled := recompile_poly.comp (encode_poly.comp source)
  have same := beq compiled given
  exact bool_and' (bool_and' (sourceWidthCheck_poly.comp source) same) (sourceCapCheck_poly.comp source)

theorem solveDecoded_poly : ComputableInPolyTime solveDecoded encParityCNF (encOption encBool) := by
  have check := checkDecoded_poly.comp ((id' (encIn := encParityCNF)).prod decodeImage_poly)
  have solve := solveTwoReads_poly.comp decodeImage_poly
  exact check.ite ((optionSome encBool).comp solve) (const none)

end CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles

#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.decodeImage_poly
#print axioms CanonicalResidual.ParityElimination.WidthTwo.IsolatedTriangles.solveDecoded_poly
