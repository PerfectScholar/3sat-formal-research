import ResidualLinearPacketSyndromeWedgeReadoutPairSolve
import ResidualLinearPacketSyndromeWedgeReadoutPinNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open CanonicalResidual.SameScopeTrim.BinaryClosure (fastTwo_poly)
open AffineRows (Eqn Equations encEqn)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "factorPoly" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.solve_poly

set_option maxHeartbeats 3700000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev Q := AffineClauseVolume.encQuery
private abbrev Ns := encList N
private abbrev P := encPair N N
private abbrev Ps := encList P
private abbrev O := encOption B
private abbrev V := encPair P Ns
private abbrev J := encPair G P
private abbrev I := encPair Q P
private abbrev W := encPair N (encPair N N)
private abbrev T := encPair G (encPair encBoard (encList W))

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E Ns := by fun_prop
private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop

theorem coefficient_poly :
    ComputableInPolyTime (fun x : Nat × List Nat => coefficient x.1 x.2) (encPair N Ns) B := by
  let k := encPair N Ns
  let pos := beq (snd k N) (fst k N).fst'
  exact XORSAT.computableInPolyTime_sum.comp
    (mapToBitsWithInput (f := fun (p : Nat × List Nat) w => w == p.1) (snd N Ns) pos)

theorem outside_poly : ComputableInPolyTime (fun x : Pair × List Nat => outside x.1 x.2) V Ns := by
  let pos := snd V N
  let pair := (fst V N).fst'
  exact filterWithInput (test := fun (x : Pair × List Nat) w => w != x.1.1 && w != x.1.2)
    (snd P Ns) (bool_and' (bne pos pair.fst') (bne pos pair.snd'))

theorem names_poly : ComputableInPolyTime (fun x : Pair × List Nat => names x.1 x.2) V Ns := by
  let v := fst P Ns
  let l := snd P Ns
  let a := coefficient_poly.comp (v.fst'.prod l)
  let b := coefficient_poly.comp (v.snd'.prod l)
  exact (bool_xor.comp (a.prod b)).ite' (cons' v.snd' outside_poly) outside_poly

theorem merge_poly (b : Bool) :
    ComputableInPolyTime (fun x : Pair × Eqn => merge x.1 b x.2) (encPair P E) E := by
  let p := fst P E
  let e := snd P E
  let vars := vars_poly.comp e
  let names := names_poly.comp (p.prod vars)
  let parity := coefficient_poly.comp (p.fst'.prod vars)
  let rhs := bool_xor.comp ((rhs_poly.comp e).prod (bool_and' parity (const b)))
  exact encAffineEquation_mk_polyTime N names rhs

theorem ready_poly : ComputableInPolyTime ready J B := by
  let fp := fst J E
  let pair := fp.snd'
  let width := (length_list N).comp (names_poly.comp (pair.prod (vars_poly.comp (snd J E))))
  let fits := allWithInput (test := fun (fp : Equations × Pair) (e : Eqn) =>
    decide ((names fp.2 e.vars).length ≤ 2)) (fst G P) (unary_le' width (const 2))
  let p := snd G P
  exact bool_and' (bne p.fst' p.snd') fits

private theorem firstWide_poly : ComputableInPolyTime ReadoutPin.firstWide G (encOption E) :=
  findWithInput (test := fun (_ : Equations) (r : Eqn) => decide (2 < r.vars.length)) id'
    (unary_lt' (const 2) ((length_list N).comp (vars_poly.comp (snd G E))))

theorem localPairs_poly : ComputableInPolyTime localPairs Ns Ps := by
  let size (n : Nat) := decide_eq' (length_list N) (const (encOut := encUnary) n)
  let get (i : Nat) := listGetDWithInput (id' (encIn := Ns)) (const (encOut := encUnary) i) 0
  let x := get 0
  let y := get 1
  let z := get 2
  let w := get 3
  let nil := const (encIn := Ns) (encOut := Ps) []
  let triple := cons' (x.prod y) (cons' (x.prod z) (cons' (y.prod z) nil))
  let quad := cons' (x.prod y) (cons' (x.prod z) (cons' (x.prod w)
    (cons' (y.prod z) (cons' (y.prod w) (cons' (z.prod w) nil)))))
  refine ((size 3).ite' triple ((size 4).ite' quad nil)).of_enc_eq ?_
  intro vs
  rcases vs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,rest⟩⟩⟩⟩⟩ <;> rfl

theorem candidates_poly : ComputableInPolyTime candidates G Ps := by
  let bounded := optionMapWithInput (f := fun (_ : Equations) (e : Eqn) => localPairs e.vars)
    firstWide_poly (localPairs_poly.comp (vars_poly.comp (snd G E)))
  exact optionGetDWithInput bounded (const [])

theorem choose_poly : ComputableInPolyTime choose G (encOption P) :=
  findWithInput (test := fun (F : Equations) p => ready (F,p)) candidates_poly ready_poly

theorem branchCNF_poly (b : Bool) :
    ComputableInPolyTime (fun x : AffineClauseVolume.Query × Pair => branchCNF x.1 x.2 b) I C := by
  let q := fst Q P
  let p := snd Q P
  let vars := cons' p.fst' (cons' p.snd' (const (encOut := Ns) []))
  let relation := encAffineEquation_mk_polyTime N vars (const (encOut := B) b)
  have cut : ComputableInPolyTime (fun x : AffineClauseVolume.Query × Pair => x.1.1.map (merge x.2 b)) I G :=
    mapWithInput (f := fun (x : AffineClauseVolume.Query × Pair) e => merge x.2 b e)
      q.fst' ((merge_poly b).comp ((fst I E).snd'.prod (snd I E)))
  exact listAppend' q.snd' (Cofactor.AffineHorn.asCNF_poly.comp (cons' relation cut))

theorem branchPair_poly :
    ComputableInPolyTime (fun x : AffineClauseVolume.Query × Pair => branchPair x.1 x.2) I B :=
  bool_or' (fastTwo_poly.comp (branchCNF_poly false)) (fastTwo_poly.comp (branchCNF_poly true))

theorem splitJudge_poly : ComputableInPolyTime splitJudge Q O :=
  (BinaryReadout.clauseCheck_poly.comp (snd G C)).ite'
    (optionMapWithInput (f := fun (q : AffineClauseVolume.Query) p => branchPair q p)
      (choose_poly.comp (fst G C)) branchPair_poly) (const none)

theorem packetJudge_poly : ComputableInPolyTime packetJudge Q O :=
  BinaryReadout.prefer_poly splitJudge_poly ReadoutPin.packetJudge_poly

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

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ReadoutPair
