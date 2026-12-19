import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev W := encPair encNat I
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState

theorem rank_poly : ComputableInPolyTime rank Ts U := by
  let flat := (flatten W).comp (map (fst V Is))
  let total := (length_list W).comp flat
  refine (unary_add' total (length_list T)).of_enc_eq ?_
  intro rs
  simp [rank,List.sum_map_add,Function.comp_def]

theorem tick_poly : ComputableInPolyTime (fun q : Nat×TallyState=>tick q.1 q.2) (encPair U S) S := by
  let old := snd U S
  let fresh := step_poly
  let before := rank_poly.comp old.snd'
  let after := rank_poly.comp fresh.snd'
  exact ((unary_lt' after before).ite fresh old).of_enc_eq (fun _=>by simp [tick,Function.comp_apply])

#print axioms rank_poly
#print axioms tick_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyBank.Closure
