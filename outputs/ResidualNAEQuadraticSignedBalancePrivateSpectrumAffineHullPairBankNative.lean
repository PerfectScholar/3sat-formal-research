import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullPairBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyState encTallyRow encTallyState)
open Global (MaskState encMaskState)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open WidePortObstruction.ParityRow.PrivatePairs.Extract (State Models)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev M := encList N
private abbrev T := encTallyRow
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev O := encOption B
private abbrev P := encPair T T
private abbrev X := encPair U P
private abbrev Y := encPair U T
private abbrev Z := encPair U S

attribute [local irreducible] initial signed hull in
theorem consequences_given_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>
    match initial p.1 p.2 with
    | none=>[⟨[],true⟩]
    | some anchor=>signed (hull p.1 p.2 anchor) anchor) Y G := by
  let ctx := fst Y M
  let a := snd Y M
  let shape := hull_poly.comp (ctx.fst'.prod (ctx.snd'.prod a))
  let next := signed_poly.comp (shape.prod a)
  let empty := const (encIn:=Y) (encOut:=G) [⟨[],true⟩]
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow) anchor=>signed (hull p.1 p.2 anchor) anchor)
    initial_poly empty next).of_enc_eq
  intro p
  cases initial p.1 p.2 <;> rfl

attribute [local irreducible] pack initial signed hull in
theorem constraints_poly : ComputableInPolyTime (fun p : Nat×TallyRow×TallyRow=>constraints p.1 p.2.1 p.2.2) X G :=
  consequences_given_poly.comp ((budget_poly.comp (fst U P)).prod pack_poly)

attribute [local irreducible] constraints in
theorem pair_board_poly : ComputableInPolyTime (fun p : Nat×TallyState=>pairBoard p.1 p.2) Z G := by
  let pairs := (CliqueBalance.pairs_poly T).comp (snd U S).snd'
  let args := (fst Z P).fst'.prod (snd Z P)
  exact flatMapWithInput (encB:=E) (f:=fun (p : Nat×TallyState) (rq : TallyRow×TallyRow)=>constraints p.1 rq.1 rq.2)
    pairs (constraints_poly.comp args)

theorem strengthen_poly : ComputableInPolyTime (fun p : Nat×TallyState=>strengthen p.1 p.2) Z S :=
  (listAppend' (snd U S).fst' pair_board_poly).prod (snd U S).snd'

attribute [local irreducible] strengthen Shared.solve in
theorem solve_pair_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solvePair k p.1 p.2) Z O :=
  (Shared.solve_poly k).comp ((fst U S).prod strengthen_poly)

attribute [local irreducible] solvePair Shared.solve in
theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyState=>solve k p.1 p.2) Z O := by
  apply (optionElimWithInput (body:=fun (_ : Nat×TallyState) b=>some b) (solve_pair_poly k)
    (Shared.solve_poly k) ((optionSome B).comp (snd Z B))).of_enc_eq
  intro p
  cases h : solvePair k p.1 p.2 <;> simp [solve,h]

def solveMask (k : Nat) (s : MaskState) : Option Bool := solve k (TallyProject.budget s) (CombinedJoint.maskRun s)

theorem solve_mask_exact (k : Nat) (s : MaskState) (b : Bool) (hit : solveMask k s=some b) :
    b=true↔∃ a,Global.MaskModels s a :=
  (solve_exact k _ _ (CombinedJoint.mask_run_valid s) b hit).trans (CombinedJoint.mask_run_exact s)

attribute [local irreducible] solve CombinedJoint.maskRun in
theorem solve_mask_poly (k : Nat) : ComputableInPolyTime (solveMask k) encMaskState O :=
  (solve_poly k).comp (TallyProject.budget_poly.prod CombinedJoint.mask_run_poly)

def solveBank (k : Nat) (s : State) : Option Bool := solveMask k (Global.reduce s)

theorem solve_bank_exact (k : Nat) (s : State) (b : Bool) (hit : solveBank k s=some b) : b=true↔∃ a,Models s a :=
  (solve_mask_exact k (Global.reduce s) b hit).trans (Global.reduce_exact s)

attribute [local irreducible] solveMask Global.reduce in
theorem solve_bank_poly (k : Nat) : ComputableInPolyTime (solveBank k) (encPair XORSAT.encoding encBalances) O :=
  (solve_mask_poly k).comp Global.reduce_poly

#print axioms constraints_poly
#print axioms pair_board_poly
#print axioms strengthen_poly
#print axioms solve_pair_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair
