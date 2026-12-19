import ResidualLinearPacketSyndromeWedgeReadoutPinSolve
import ResidualLinearPacketSyndromeWedgeBinaryReadoutNative
import ResidualSameScopeBinaryClosureNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SameScopeTrim.BinaryClosure (fastTwo_poly)
open AffineRows (Eqn Equations encEqn)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "factorPoly" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve_poly

set_option maxHeartbeats 3300000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev Q := AffineClauseVolume.encQuery
private abbrev Ns := encList N
private abbrev R := encClause N
private abbrev O := encOption B
private abbrev V := encPair E N
private abbrev J := encPair G N
private abbrev I := encPair Q N
private abbrev W := encPair N (encPair N N)
private abbrev T := encPair G (encPair encBoard (encList W))

private theorem names_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E Ns := by fun_prop
private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop

theorem remaining_poly : ComputableInPolyTime (fun p : Eqn × Nat => remaining p.2 p.1) V Ns :=
  filterWithInput (test := fun (p : Eqn × Nat) w => w != p.2)
    (names_poly.comp (fst E N)) (bne (snd V N) (fst V N).snd')

theorem strip_poly (b : Bool) : ComputableInPolyTime (fun p : Eqn × Nat => strip p.2 b p.1) V E := by
  let source := names_poly.comp (fst E N)
  let pos := beq (snd V N) (fst V N).snd'
  let rest := mapToBitsWithInput (f := fun (p : Eqn × Nat) w => w == p.2 && b)
    source (bool_and' pos (const b))
  let parity := XORSAT.computableInPolyTime_sum.comp rest
  let rhs := bool_xor.comp ((rhs_poly.comp (fst E N)).prod parity)
  exact encAffineEquation_mk_polyTime N remaining_poly rhs

theorem ready_poly : ComputableInPolyTime ready J B := by
  let ptr := (snd J E).prod (fst J E).snd'
  let cut := (length_list N).comp (remaining_poly.comp ptr)
  exact allWithInput (test := fun (p : Equations × Nat) e => decide ((remaining p.2 e).length ≤ 2))
    (fst G N) (unary_le' cut (const 2))

private theorem firstWide_poly : ComputableInPolyTime firstWide G (encOption E) := by
  let e := snd G E
  exact findWithInput (test := fun (_ : Equations) r => decide (2 < r.vars.length)) id'
    (unary_lt' (const 2) ((length_list N).comp (names_poly.comp e)))

theorem candidates_poly : ComputableInPolyTime candidates G Ns := by
  let vars := names_poly.comp (snd G E)
  let short := unary_le' ((length_list N).comp vars) (const 3)
  have boundedVars : ComputableInPolyTime
      (fun p : Equations × Eqn => if p.2.vars.length ≤ 3 then p.2.vars else []) (encPair G E) Ns :=
    (short.ite' vars (const (encOut := Ns) [])).of_enc_eq (fun p => by simp)
  let bounded := optionMapWithInput
    (f := fun (_ : Equations) e => if e.vars.length ≤ 3 then e.vars else [])
    firstWide_poly boundedVars
  exact optionGetDWithInput bounded (const [])

theorem choose_poly : ComputableInPolyTime choose G (encOption N) :=
  findWithInput (test := fun (F : Equations) v => ready (F,v)) candidates_poly ready_poly

theorem branchCNF_poly (b : Bool) :
    ComputableInPolyTime (fun x : AffineClauseVolume.Query × Nat => branchCNF x.1 x.2 b) I C := by
  let q := fst Q N
  let pivot := snd Q N
  have cut : ComputableInPolyTime (fun x : AffineClauseVolume.Query × Nat => x.1.1.map (strip x.2 b)) I G :=
    mapWithInput (f := fun (x : AffineClauseVolume.Query × Nat) e => strip x.2 b e)
      q.fst' ((strip_poly b).comp ((snd I E).prod (fst I E).snd'))
  let appended := listAppend' q.snd' (Cofactor.AffineHorn.asCNF_poly.comp cut)
  let unit := cons' (pivot.prod (const (encOut := B) b)) (const (encOut := R) [])
  exact cons' unit appended

theorem branchPair_poly : ComputableInPolyTime (fun x : AffineClauseVolume.Query × Nat => branchPair x.1 x.2) I B :=
  bool_or' (fastTwo_poly.comp (branchCNF_poly false))
    (fastTwo_poly.comp (branchCNF_poly true))

theorem splitJudge_poly : ComputableInPolyTime splitJudge Q O :=
  (BinaryReadout.clauseCheck_poly.comp (snd G C)).ite'
    (optionMapWithInput (f := fun (p : AffineClauseVolume.Query) v => branchPair p v)
      (choose_poly.comp (fst G C)) branchPair_poly) (const none)

theorem packetJudge_poly : ComputableInPolyTime packetJudge Q O :=
  BinaryReadout.prefer_poly BinaryReadout.binaryJudge_poly
    (BinaryReadout.prefer_poly splitJudge_poly AffineClauseVolume.BoundedOverlap.solve_poly)

theorem direct_poly : ComputableInPolyTime direct Q O :=
  CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect_poly.comp
    ((map packetJudge_poly).comp Joint.packets_poly)

theorem mixedJudge_poly : ComputableInPolyTime mixedJudge Q O :=
  BinaryReadout.prefer_poly direct_poly factorPoly

theorem judge_poly : ComputableInPolyTime judge T O :=
  BinaryReadout.prefer_poly CoverFour.judge_poly (mixedJudge_poly.comp ComponentReadout.mixed_poly)

theorem solve_poly : ComputableInPolyTime solve T O := judge_poly.comp CoverFour.fastClose_poly

attribute [local irreducible] solve toPositiveOneInExactThreeSATThree in
theorem solveCNF_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_poly.comp (fromPositive_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPin
