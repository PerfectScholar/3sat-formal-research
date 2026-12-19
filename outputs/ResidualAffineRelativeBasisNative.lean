import ResidualAffineRelativeBasisSolver

namespace CanonicalResidual.AffineRelativeBasis

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary)

private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev A := encPair G G
private abbrev S := encPair G encCNF
private abbrev O := encOption encBool
private abbrev N := encList encNat

private theorem step_poly : ComputableInPolyTime
    (fun p : ((Equations × Equations) × Equations) × Eqn => step p.1.1.1 p.1.2 p.2)
    (encPair (encPair A G) E) G := by
  let args := fst (encPair A G) E
  let e := snd (encPair A G) E
  let kept := args.snd'
  let background := args.fst'.fst'
  let known := AffineWidthTwo.implies_poly.comp ((listAppend' kept background).prod e)
  exact known.ite kept (cons' e kept)

private theorem step_growth (h kept : Equations) (e : Eqn) :
    (G (step h kept e)).length ≤ (G kept).length + (2*(E e).length+1) := by
  unfold step
  split
  · exact Nat.le_add_right _ _
  · change ((encList E) (e :: kept)).length ≤ ((encList E) kept).length + (2*(E e).length+1)
    simp only [encList_cons,List.length_append,length_frame]
    omega

set_option maxHeartbeats 1300000 in
theorem select_poly :
    ComputableInPolyTime (fun p : Equations × Equations => select p.1 p.2) A G := by
  unfold select
  have rows : ComputableInPolyTime (fun p : Equations × Equations => p.2) A (encList E) :=
    snd G G
  refine foldlWithInput_of_bounded_growth (encA := E) (encL := encList E) (encB := G)
    (list := Prod.snd) (step := fun p : Equations × Equations => step p.1)
    (growth := fun p => 2 * (A p).length + 1) (const [])
    ⟨rows,step_poly,inferInstance,inferInstance⟩ ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
  intro p kept e used
  have len : (E e).length ≤ (A p).length :=
    (length_le_encList_of_mem E used).trans (length_le_encPair_right G G p)
  exact (step_growth p.1 kept e).trans (by omega)

theorem solveBudget_poly (k : Nat) : ComputableInPolyTime (solveBudget k) S O := by
  induction k with
  | zero => exact BinaryFrameMonomials.solveCap_poly 0
  | succ k ih =>
    have fits := unary_le' ((length_list E).comp (fst G encCNF)) (const (encOut := encUnary) k)
    exact (fits.ite ih (BinaryFrameMonomials.solveCap_poly (k+1))).of_enc_eq (fun s => by
      by_cases h : s.1.length ≤ k <;> simp [solveBudget,h])

private theorem project_poly : ComputableInPolyTime project S S := by
  have names : ComputableInPolyTime (fun s : State => AffineAbsorption.hidden (s,[])) S N :=
    AffineAbsorption.hidden_poly.comp (id'.prod (const []))
  exact (AffineRows.project_poly.comp ((fst G encCNF).prod names)).prod (snd G encCNF)

theorem solveGiven_poly (k : Nat) :
    ComputableInPolyTime (fun p : State × Equations => solveGiven k p.1 p.2) (encPair S G) O := by
  let state := fst S G
  let known := snd S G
  let system := state.fst'
  have consistent := XORSAT.computableInPolyTime_solve.comp (listAppend' system known)
  have kept := select_poly.comp (known.prod system)
  exact consistent.ite ((solveBudget_poly k).comp (kept.prod state.snd')) (const (some false))

set_option maxHeartbeats 550000 in
theorem solveRank_poly (k : Nat) : ComputableInPolyTime (solveRank k) S O := by
  let R := BatchBinary.encRow
  have short : ComputableInPolyTime (fun p : State × Clause Nat => binary p.2)
      (encPair S R) encBool :=
    unary_le' ((length_list BatchBinary.encLit).comp (snd S R)) (const (encOut := encUnary) 2)
  have width : ComputableInPolyTime (fun s : State => s.2.all binary) S encBool :=
    allWithInput (test := fun (_ : State) r => binary r) (snd G encCNF) short
  have known : ComputableInPolyTime (fun s : State => AffineFrameConsequences.hull s.2) S G :=
    AffineFrameConsequences.hull_poly.comp (snd G encCNF)
  let gather (s : State) : State × Equations := (project s,AffineFrameConsequences.hull s.2)
  let execute (p : State × Equations) : Option Bool := solveGiven k p.1 p.2
  have supplied : ComputableInPolyTime gather S (encPair S G) := project_poly.prod known
  have compiled : ComputableInPolyTime execute (encPair S G) O := solveGiven_poly k
  have routine := ComputableInPolyTime.comp (encIn := S) (encMid := encPair S G) (encOut := O)
    (f := execute) (g := gather) compiled supplied
  refine (width.ite routine (const (encOut := O) none)).of_enc_eq ?_
  intro s
  change O (solveRank k s) = O (if s.2.all binary then execute (gather s) else none)
  unfold solveRank execute gather
  rfl

set_option maxHeartbeats 1300000 in
theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) encCNF O := by
  let prepared := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := N) []))
  let fresh := (solveRank_poly k).comp prepared
  have found := optionMapWithInput (f := fun (_ : CNF Nat) b => some b)
    fresh ((optionSome encBool).comp (snd encCNF encBool))
  exact (optionGetDWithInput found (BinaryFrameMonomials.decideCNF_poly k)).of_enc_eq (fun f => by
    cases h : solveRank k (AffineAbsorption.reduce (f,[])) <;> simp [decideCNF,h])

end CanonicalResidual.AffineRelativeBasis
