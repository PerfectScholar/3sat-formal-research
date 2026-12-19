import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairMixed

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open BoundaryAgreement (support)
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn encEqn labels_poly)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations_poly)
open FourPortProjection.Aggregate (support_poly)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev G := XORSAT.encoding
private abbrev S := encPair G RS
private abbrev F := Feedback.encState
private abbrev Ps := encPins
private abbrev O := encOption B

theorem hidden_poly : ComputableInPolyTime hidden S Ns := by
  let labels := labels_poly.comp (fst G RS)
  let residual := support_poly.comp (snd G RS)
  exact filterWithInput (test:=fun (s : State) x=> !(support s.2).contains x) labels
    (bool_not.comp (contains (residual.comp (fst S N)) (snd S N)))

theorem marginal_poly : ComputableInPolyTime marginal S S :=
  (AffineRows.project_poly.comp ((fst G RS).prod hidden_poly)).prod (snd G RS)

theorem shadow_poly : ComputableInPolyTime shadow S G :=
  listAppend' (fst G RS) (AffineProjection.even_rows_poly.comp (snd G RS))

theorem pins_poly : ComputableInPolyTime pins S Ps := by
  let ns := (AutarkyProfile.dedup_poly N).comp (support_poly.comp (snd G RS))
  exact AffineProjection.force_pool_poly.comp (ns.prod shadow_poly)

theorem relaxed_poly : ComputableInPolyTime relaxed S F := pins_poly.prod (snd G RS)

theorem recovered_poly : ComputableInPolyTime recovered S G :=
  listAppend' (equations_poly.comp pins_poly) (AffineProjection.even_rows_poly.comp (snd G RS))

theorem exact_gate_poly : ComputableInPolyTime exactGate S B :=
  allWithInput (test:=fun (s : State) (e : Eqn)=>AffineWidthTwo.implies (recovered s,e))
    (fst G RS) (AffineWidthTwo.implies_poly.comp ((recovered_poly.comp (fst S encEqn)).prod (snd S encEqn)))

theorem finish_poly : ComputableInPolyTime
    (fun q : State×Bool=>finish q.1 q.2) (encPair S B) O :=
  (snd S B).ite ((exact_gate_poly.comp (fst S B)).ite
    (const (encOut:=O) (some true)) (const none)) (const (some false))

attribute [local irreducible] ParityRow.Bank.Entry.solve XORSAT.solve in
theorem probe_poly (k : Nat) : ComputableInPolyTime (probe k) S O := by
  let empty := (listIsEmpty' R).comp (snd G RS)
  let affine := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp (fst G RS))
  let allowed := XORSAT.computableInPolyTime_solve.comp shadow_poly
  let backend := (ParityRow.Bank.Entry.solve_poly k).comp relaxed_poly
  let read := optionElimWithInput (body:=fun (s : State) b=>finish s b)
    backend (const (encOut:=O) none) finish_poly
  refine (empty.ite affine (allowed.ite read (const (encOut:=O) (some false)))).of_enc_eq ?_
  intro s
  by_cases h : s.2.isEmpty
  · simp [probe,h,Function.comp_apply]
  · cases g : XORSAT.solve (shadow s)
    · simp [probe,h,g,Function.comp_apply]
    · cases r : ParityRow.Bank.Entry.solve k (relaxed s) <;> simp [probe,h,g,r,Function.comp_apply]

theorem solve_mixed_poly (k : Nat) : ComputableInPolyTime (solveMixed k) S O :=
  (probe_poly k).comp (marginal_poly.comp reduce_poly)

theorem as_mixed_poly : ComputableInPolyTime asMixed F S :=
  (equations_poly.comp (fst Ps RS)).prod (snd Ps RS)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) F O :=
  CliqueBalance.Recover.FourBoundary.or_else_poly ((solve_mixed_poly k).comp as_mixed_poly)
    (ParityRow.Bank.Entry.solve_poly k)

#print axioms marginal_poly
#print axioms exact_gate_poly
#print axioms probe_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.ParityRow.PrivatePairs.Extract.Mixed
