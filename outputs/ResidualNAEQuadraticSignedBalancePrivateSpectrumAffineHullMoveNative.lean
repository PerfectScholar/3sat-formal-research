import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullMoveBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (encBalances)
open Direction (TallyRow TallyState encTallyRow encTallyState)
open Global (MaskState encMaskState)
open Gram (Vector)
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
private abbrev P := encPair N N
private abbrev Ps := encList P
private abbrev X := encPair T T
private abbrev Y := encPair X M
private abbrev F := encPair X (encPair N P)
private abbrev J := encPair X (encPair M Ps)
private abbrev Z := encPair U S

theorem names_poly : ComputableInPolyTime (fun p : TallyRow×TallyRow=>names p.1 p.2) X M :=
  (AutarkyProfile.dedup_poly N).comp (listAppend' (TallyProject.names_poly.comp (fst T T).fst')
    (TallyProject.names_poly.comp (snd T T).fst'))

theorem xor_poly : ComputableInPolyTime (fun p : Mask×Mask=>Period.xorMask p.1 p.2) (encPair M M) M := by
  let ctx := fst (encPair M M) N
  let v := snd (encPair M M) N
  let one := filterWithInput (test:=fun (p : Mask×Mask) x=> !p.2.contains x)
    (fst M M) (bool_not.comp (contains ctx.snd' v))
  let two := filterWithInput (test:=fun (p : Mask×Mask) x=> !p.1.contains x)
    (snd M M) (bool_not.comp (contains ctx.fst' v))
  exact listAppend' one two

theorem meets_poly : ComputableInPolyTime (fun p : TallyRow×TallyRow×Mask=>meets p.1 p.2.1 p.2.2)
    (encPair T (encPair T M)) B := by
  let a := fst T (encPair T M)
  let b := (snd T (encPair T M)).fst'
  let m := (snd T (encPair T M)).snd'
  let x := Period.QuotientRow.read_mask_poly.comp (m.prod a.fst')
  let y := Period.QuotientRow.read_mask_poly.comp (m.prod b.fst')
  exact bool_and' (contains a.snd' x) (contains b.snd' y)

attribute [local irreducible] meets Period.xorMask in
theorem check_move_poly : ComputableInPolyTime (fun p : (TallyRow×TallyRow)×Nat×(Nat×Nat)=>checkMove p.1.1 p.1.2 p.2.1 p.2.2) F B := by
  let r := fst X (encPair N P)
  let v := (snd X (encPair N P)).fst'
  let p := (snd X (encPair N P)).snd'
  let m := cons' p.fst' (cons' p.snd' (const (encOut:=M) []))
  let one := cons' v (const (encOut:=M) [])
  let flip := xor_poly.comp (one.prod m)
  let a := meets_poly.comp (r.fst'.prod (r.snd'.prod m))
  let b := meets_poly.comp (r.fst'.prod (r.snd'.prod flip))
  exact bool_and' a b

attribute [local irreducible] names checkMove in
theorem check_poly : ComputableInPolyTime (fun p : TallyRow×TallyRow=>check p.1 p.2) X B := by
  let first := (id' (encIn:=X)).prod names_poly
  let ns := snd X M
  let stage := ((fst X M).prod (ns.prod ((CliqueBalance.pairs_poly N).comp ns))).comp first
  let ctx := fst (encPair J N) P
  let args := ctx.fst'.fst'.prod (ctx.snd'.prod (snd (encPair J N) P))
  let has := anyWithInput (test:=fun (p : ((TallyRow×TallyRow)×Mask×List (Nat×Nat))×Nat) xy=>
    checkMove p.1.1.1 p.1.1.2 p.2 xy)
    (fst J N).snd'.snd' (check_move_poly.comp args)
  let all := allWithInput (test:=fun (p : (TallyRow×TallyRow)×Mask×List (Nat×Nat)) v=>
    p.2.2.any (checkMove p.1.1 p.1.2 v)) (snd X (encPair M Ps)).fst' has
  exact all.comp stage

theorem skip_poly : ComputableInPolyTime (fun p : TallyRow×TallyRow=>skip p.1 p.2) X B :=
  bool_and' (bool_not.comp ((listIsEmpty' N).comp names_poly)) check_poly

attribute [local irreducible] skip Pair.constraints in
theorem constraints_poly : ComputableInPolyTime (fun p : Nat×TallyRow×TallyRow=>constraints p.1 p.2.1 p.2.2) (encPair U X) G := by
  let yes := skip_poly.comp (snd U X)
  exact (yes.ite (const (encOut:=G) []) Pair.constraints_poly).of_enc_eq (fun p=>by simp [constraints,Function.comp_apply])

attribute [local irreducible] constraints in
theorem board_poly : ComputableInPolyTime (fun p : Nat×TallyState=>board p.1 p.2) Z G := by
  let pairs := (CliqueBalance.pairs_poly T).comp (snd U S).snd'
  let args := (fst Z X).fst'.prod (snd Z X)
  exact flatMapWithInput (encB:=E) (f:=fun (p : Nat×TallyState) (rq : TallyRow×TallyRow)=>constraints p.1 rq.1 rq.2)
    pairs (constraints_poly.comp args)

theorem strengthen_poly : ComputableInPolyTime (fun p : Nat×TallyState=>strengthen p.1 p.2) Z S :=
  (listAppend' (snd U S).fst' board_poly).prod (snd U S).snd'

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

#print axioms meets_poly
#print axioms check_move_poly
#print axioms check_poly
#print axioms constraints_poly
#print axioms board_poly
#print axioms solve_bank_exact
#print axioms solve_bank_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Move
