import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosureStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow TallyState encVector encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def rowFlag (cap : Nat) (r : TallyRow) : Bool :=
  let ns := rowNames r.1
  ns.dedup==ns && decide (TallyProject.mass r.1≤cap)

theorem rowFlag_exact (cap : Nat) (r : TallyRow) : rowFlag cap r=true↔TallyProject.Valid cap r := by
  simp [rowFlag,TallyProject.Valid,rowNames,List.dedup_eq_self]

def validFlag (cap : Nat) (s : TallyState) : Bool := s.2.all (rowFlag cap)

theorem validFlag_exact (cap : Nat) (s : TallyState) : validFlag cap s=true↔ValidState cap s := by
  simp only [validFlag,List.all_eq_true,rowFlag_exact,ValidState]

def safeTick (cap : Nat) (s : TallyState) : TallyState := if validFlag cap s then tick cap s else s

theorem safe_iterate (cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    (safeTick cap)^[n] s=(tick cap)^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    simp [safeTick,(validFlag_exact cap _).mpr (iterate_valid cap n s valid)]

def run (cap : Nat) (s : TallyState) : TallyState := (safeTick cap)^[rank s.2+1] s

theorem run_eq (cap : Nat) (s : TallyState) (valid : ValidState cap s) : run cap s=close cap s :=
  safe_iterate cap _ s valid

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev X := encPair U S

theorem rowFlag_poly : ComputableInPolyTime (fun q : Nat×TallyRow=>rowFlag q.1 q.2) (encPair U T) B := by
  let r := (snd U T).fst'
  let ns := TallyProject.names_poly.comp r
  let unique := beq ((AutarkyProfile.dedup_poly N).comp ns) ns
  let fits := binary_le' (TallyProject.mass_poly.comp r) (unary_to_binary.comp (fst U T))
  exact (bool_and' unique fits).of_enc_eq (fun _=>rfl)

theorem validFlag_poly : ComputableInPolyTime (fun q : Nat×TallyState=>validFlag q.1 q.2) X B := by
  let cap := (fst X T).fst'
  exact allWithInput (test:=fun (q : Nat×TallyState) r=>rowFlag q.1 r) (snd U S).snd'
    (rowFlag_poly.comp (cap.prod (snd X T)))

theorem safe_tick_poly : ComputableInPolyTime (fun q : Nat×TallyState=>safeTick q.1 q.2) X S :=
  validFlag_poly.ite tick_poly (snd U S)

theorem safe_storage (cap n : Nat) (s : TallyState) :
    (S ((safeTick cap)^[n] s)).length ≤ stateBits (X (cap,s)).length := by
  by_cases yes : validFlag cap s=true
  · rw [safe_iterate cap n s ((validFlag_exact cap s).mp yes)]
    exact iterate_storage cap n s ((validFlag_exact cap s).mp yes)
  · have fixed : safeTick cap s=s := by simp [safeTick,yes]
    rw [Function.iterate_fixed fixed]
    have baseLe : (S s).length≤(X (cap,s)).length := length_le_encPair_right U S (cap,s)
    unfold stateBits
    omega

theorem run_poly : ComputableInPolyTime (fun q : Nat×TallyState=>run q.1 q.2) X S :=
  iterateWith (par:=Prod.fst) (step:=safeTick) (fst U S)
    (unary_add' (rank_poly.comp (snd U S).snd') (const 1)) (snd U S)
    safe_tick_poly stateBits_poly (fun q n _=>safe_storage q.1 n q.2)

def maskRun (s : MaskState) : TallyState := run (TallyProject.budget s) (Direction.reduce s)

theorem mask_run_exact (s : MaskState) : (∃ a,Direction.Models (maskRun s) a)↔∃ a,Global.MaskModels s a := by
  unfold maskRun
  rw [run_eq _ _ (TallyProject.reduce_valid s),close_exact _ _ (TallyProject.reduce_valid s)]
  exact exists_congr (Direction.reduce_exact s)

theorem mask_run_private_free (s : MaskState) (r : TallyRow) (rm : r∈(maskRun s).2) :
    hiddenNames (maskRun s) r=[] := by
  unfold maskRun at rm ⊢
  rw [run_eq _ _ (TallyProject.reduce_valid s)] at rm ⊢
  exact close_private_free _ _ r rm

theorem mask_run_poly : ComputableInPolyTime maskRun encMaskState S :=
  run_poly.comp (TallyProject.budget_poly.prod Direction.reduce_poly)

#print axioms validFlag_exact
#print axioms safe_storage
#print axioms run_poly
#print axioms mask_run_exact
#print axioms mask_run_private_free
#print axioms mask_run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure
