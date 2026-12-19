import ResidualAffineFrameRankOne

namespace CanonicalResidual.AffineFrameRankOne

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary)

private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev B := encPair G G
private abbrev S := encPair G encCNF
private abbrev N := encList encNat
private abbrev O := encOption encBool

private theorem pivot_poly : ComputableInPolyTime pivot B (encOption E) := by
  let input := encPair B E
  have get : ComputableInPolyTime (fun p : Boards × Eqn => (p.1.1,p.2)) input (encPair G E) :=
    (fst B E).fst'.prod (snd B E)
  exact findWithInput (test := fun (p : Boards) e => !AffineWidthTwo.implies (p.1,e))
    (snd G G) (bool_not.comp (AffineWidthTwo.implies_poly.comp get))

set_option maxHeartbeats 1200000 in
theorem one_poly : ComputableInPolyTime one B (encOption E) := by
  let I := encPair B E
  let op := encOption E
  have assume : ComputableInPolyTime (fun p : Boards × Eqn => p.2 :: p.1.1) I G :=
    cons' (snd B E) (fst B E).fst'
  have read : ComputableInPolyTime (fun p : (Boards × Eqn) × Eqn => (p.1.2 :: p.1.1.1,p.2))
      (encPair I E) (encPair G E) :=
    (assume.comp (fst I E)).prod (snd I E)
  have inspect : ComputableInPolyTime (fun p : Boards × Eqn =>
      p.1.2.all (fun r => AffineWidthTwo.implies (p.2 :: p.1.1,r))) I encBool :=
    allWithInput (test := fun (p : Boards × Eqn) r => AffineWidthTwo.implies (p.2 :: p.1.1,r))
      (fst B E).snd' (AffineWidthTwo.implies_poly.comp read)
  have out := inspect.ite ((optionSome E).comp (snd B E)) (const (encOut := op) none)
  have selected := optionMapWithInput
    (f := fun (p : Boards) e => if p.2.all (fun r => AffineWidthTwo.implies (e :: p.1,r)) then some e else none)
    pivot_poly out
  exact (optionGetDWithInput selected (const (encOut := op) (some ⟨[],false⟩))).of_enc_eq (fun p => by
    cases h : pivot p <;> simp [one,h])

theorem check_poly : ComputableInPolyTime check B O := by
  have yes := XORSAT.computableInPolyTime_solve.comp (listAppend' (snd G G) (fst G G))
  have accept := optionMapWithInput (f := fun (_ : Boards) (_ : Eqn) => true) one_poly
    (const (encOut := encBool) true)
  exact yes.ite accept (const (some false))

set_option maxHeartbeats 1200000 in
theorem rankSolve_poly : ComputableInPolyTime rankSolve S O := by
  let R := BatchBinary.encRow
  let test := unary_le' ((length_list BatchBinary.encLit).comp (snd S R)) (const 2)
  have width : ComputableInPolyTime (fun s : State => s.2.all binary) S encBool :=
    allWithInput (test := fun (_ : State) r => binary r) (snd G encCNF) test
  have names : ComputableInPolyTime (fun s : State => AffineAbsorption.hidden (s,[])) S N :=
    AffineAbsorption.hidden_poly.comp (id'.prod (const []))
  have projected := AffineRows.project_poly.comp ((fst G encCNF).prod names)
  have known := AffineFrameConsequences.hull_poly.comp (snd G encCNF)
  exact width.ite (check_poly.comp (known.prod projected)) (const none)

theorem solveState_poly : ComputableInPolyTime solveState S O := by
  have kept := optionMapWithInput (f := fun (_ : State) b => some b)
    AffineBinaryAbsorption.solveBinary_poly ((optionSome encBool).comp (snd S encBool))
  exact (optionGetDWithInput kept rankSolve_poly).of_enc_eq (fun s => by
    cases h : AffineBinaryAbsorption.solveBinary s <;> simp [solveState,h])

theorem decideCNF_poly : ComputableInPolyTime decideCNF encCNF O := by
  let source := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := N) []))
  exact solveState_poly.comp
    (AffineBinaryAbsorption.prune_poly.comp (AffineFrameFeedback.enrich_poly.comp source))

end CanonicalResidual.AffineFrameRankOne
