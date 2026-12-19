import ResidualBinaryFramePolynomialNative

namespace CanonicalResidual.BinaryFrameMonomials

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary)

private abbrev N := encNames
private abbrev P := encPolynomial
private abbrev G := XORSAT.encoding
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev S := encPair G encCNF
private abbrev O := encOption encBool

theorem multiply_poly : ComputableInPolyTime (fun p : Polynomial × Polynomial => multiply p.1 p.2)
    (encPair P P) P := by
  let U := encPair P P
  let J := encPair U N
  let x := fst J N
  let y := snd J N
  have products := mapWithInput (f := fun (p : (Polynomial × Polynomial) × Monomial) n => p.2 ++ n)
    (fst U N).snd' (listAppend' x.snd' y)
  exact flatMapWithInput (f := fun (p : Polynomial × Polynomial) m => p.2.map (m ++ ·))
    (fst P P) products

theorem linear_poly : ComputableInPolyTime (fun p : List Nat × Eqn => linear p.1 p.2)
    (encPair N E) P := by
  let I := encPair N E
  let bits := snd N E
  have names : ComputableInPolyTime (fun p : List Nat × Eqn => p.2.vars) I N :=
    encAffineEquation_vars_polyTime encNat bits
  have rhs := encAffineEquation_rhs_polyTime encNat bits
  have membership := contains (encA := encNat) (fst I encNat).fst' (snd I encNat)
  have values := mapToBitsWithInput (f := fun (p : List Nat × Eqn) v => p.1.contains v) names membership
  have shifted := bool_xor.comp (rhs.prod (XORSAT.computableInPolyTime_sum.comp values))
  have terms := (map (cons' (id' (encIn := encNat)) (const []))).comp names
  exact shifted.ite terms (cons' (const []) terms)

theorem product_poly (k : Nat) :
    ComputableInPolyTime (fun p : List Nat × XORSAT.System => product k p.1 p.2) (encPair N G) P := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    have es : ComputableInPolyTime (fun p : List Nat × XORSAT.System => p.2) (encPair N G) (encList E) :=
      snd N G
    have head := (headD (encA := E) (encL := encList E) (⟨[],false⟩ : Eqn)).comp es
    have next := (ComputableInPolyTime.tail (encA := E) (encL := encList E)).comp es
    exact multiply_poly.comp ((linear_poly.comp ((fst N G).prod head)).prod
      (ih.comp ((fst N G).prod next)))

set_option maxHeartbeats 1500000 in
theorem solveCap_poly (k : Nat) : ComputableInPolyTime (solveCap k) S O := by
  let R := BatchBinary.encRow
  let frame := snd G encCNF
  let fitting := unary_le' ((length_list E).comp (fst G encCNF)) (const (encOut := encUnary) k)
  let short := unary_le' ((length_list BatchBinary.encLit).comp (snd S R)) (const 2)
  have width : ComputableInPolyTime (fun s : State => s.2.all binary) S encBool :=
    allWithInput (test := fun (_ : State) r => binary r) frame short
  let I := encPair S N
  let input := fst S N
  let base := snd S N
  let f := input.snd'
  let shape := f.prod base
  let live := frameEval_poly.comp (shape.prod (const (encOut := N) []))
  have valid : ComputableInPolyTime (fun p : State × List Nat => p.1.2.eval p.2.contains) I encBool :=
    live.of_enc_eq (fun p => by
      apply congrArg encBool
      apply CNF.eval_congr
      intro v _
      change p.2.contains v = p.2.contains v + false
      cases p.2.contains v <;> rfl)
  let code := product_poly k |>.comp (base.prod input.fst')
  let pass := (optionSome encBool).comp (hasTerm_poly.comp (shape.prod code))
  have compute := (valid.ite pass (const (encOut := O) (some false))).comp
    ((id' (encIn := S)).prod (center_poly.comp frame))
  exact (bool_and' fitting width).ite compute (const none)

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) encCNF O := by
  have taken := optionMapWithInput (f := fun (_ : CNF Nat) b => some b)
    AffineFrameRankOne.decideCNF_poly ((optionSome encBool).comp (snd encCNF encBool))
  have tail := (solveCap_poly k).comp
    (AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := N) [])))
  exact (optionGetDWithInput taken tail).of_enc_eq (fun f => by
    cases h : AffineFrameRankOne.decideCNF f <;> simp [decideCNF,h])

end CanonicalResidual.BinaryFrameMonomials
