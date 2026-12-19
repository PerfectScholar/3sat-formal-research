import ResidualMonotoneSelectorAffineClausePeelSolve
import ResidualMonotoneSelectorAffineInterfaceNative
import ResidualBoundedPivotNative
import ResidualCoveredPivotNative
import ResidualAffineDisjointCoverNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin

set_option maxRecDepth 8500
set_option maxHeartbeats 2900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev A := XORSAT.encoding
private abbrev AN := AffineDenialFusion.encQuery
private abbrev G := encPair A V
private abbrev U := encPair C N
private abbrev P := encPair N N
private abbrev KS := encList P
private abbrev PS := encList KS
private abbrev Post := encPair P R
private abbrev Posts := encList Post
private abbrev PlanEnc := encPair C (encPair Posts PS)
private abbrev K := encPair P (encPair L (encPair L L))
private abbrev GS := encList (encPair P K)
private abbrev E := encPair (encList V) GS
private abbrev Q := encPair E R

theorem affineBlocks_poly : ComputableInPolyTime (fun q : AffineRows.Equations × Clause Nat =>
    affineBlocks q.1 q.2) (encPair A R) B := by
  let pins := AffineClauseVolume.deny_poly.comp (snd A R)
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (listAppend' pins (fst A R)))

private theorem covered_poly : ComputableInPolyTime (fun q : (AffineRows.Equations × CNF Nat) × Clause Nat =>
    covered q.1.1 q.1.2 q.2) (encPair (encPair A C) R) B := by
  let arg := fst (encPair A C) R
  let row := snd (encPair A C) R
  exact bool_or' (CoveredPivot.coveredPair_poly.comp (arg.snd'.prod row))
    (affineBlocks_poly.comp (arg.fst'.prod row))

theorem outside_poly : ComputableInPolyTime BoundedPivot.outsideRows U C := by
  let v := snd C N
  exact PairProjection.outsideRows_poly.comp ((fst C N).prod (v.prod v))

theorem safe_poly : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input =>
    safe q.1 q.2) (encPair A U) B := by
  let I := encPair A U
  let args := fst I R
  let exterior := outside_poly.comp args.snd'
  let guard := covered_poly.comp ((args.fst'.prod exterior).prod (snd I R))
  exact allWithInput (test := fun (q : AffineRows.Equations × BoundedPivot.Input) r =>
    covered q.1 (BoundedPivot.outsideRows q.2) r) (BoundedPivot.summary_poly.comp (snd A U)) guard

theorem eligibleBy_poly {rule : Criterion}
    (bound : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input => rule q.1 q.2)
      (encPair A U) B) : ComputableInPolyTime (fun q : Context × BoundedPivot.Input =>
    eligibleBy rule q.1 q.2) (encPair G U) B := by
  let ctx := fst G U
  let v := (snd G U).snd'
  let branch := bool_not.comp (contains ctx.snd' v)
  let board := bool_not.comp (contains (AffineRows.labels_poly.comp ctx.fst') v)
  exact bool_and' (bool_and' branch board)
    (bound.comp (ctx.fst'.prod (snd G U)))

private theorem pickBy_poly {rule : Criterion}
    (bound : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input => rule q.1 q.2)
      (encPair A U) B) : ComputableInPolyTime (fun q : Context × CNF Nat => pickBy rule q.1 q.2)
    (encPair G C) (encOption N) := by
  let I := encPair G C
  let args := fst I N
  let candidates := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  let test := (eligibleBy_poly bound).comp (args.fst'.prod (args.snd'.prod (snd I N)))
  exact findWithInput (test := fun (q : Context × CNF Nat) n => eligibleBy rule q.1 (q.2,n)) candidates test

private theorem stepBy_poly {rule : Criterion}
    (bound : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input => rule q.1 q.2)
      (encPair A U) B) : ComputableInPolyTime (fun q : Context × CNF Nat => stepBy rule q.1 q.2)
    (encPair G C) C := by
  let I := encPair G C
  let next := outside_poly.comp ((fst I N).snd'.prod (snd I N))
  exact optionElimWithInput (body := fun (q : Context × CNF Nat) n => BoundedPivot.outsideRows (q.2,n))
    (pickBy_poly bound) (snd G C) next

theorem peelBy_bits_bound (rule : Criterion) (ctx : Context) (f : CNF Nat) (n : Nat) :
    (C ((stepBy rule ctx)^[n] f)).length ≤ (C f).length :=
  length_encList_sublist R (roundsBy_sublist rule ctx f n)

theorem peelBy_poly {rule : Criterion}
    (bound : ComputableInPolyTime (fun q : AffineRows.Equations × BoundedPivot.Input => rule q.1 q.2)
      (encPair A U) B) : ComputableInPolyTime (fun q : Context × CNF Nat => peelBy rule q.1 q.2)
    (encPair G C) C := by
  let input := snd G C
  let budget := (length_list R).comp input
  exact iterateWith (par := Prod.fst) (step := stepBy rule) (fst G C) budget input (stepBy_poly bound)
    input.polyBounded_length (fun q n _ => peelBy_bits_bound rule q.1 q.2 n)

theorem eligible_poly : ComputableInPolyTime (fun q : Context × BoundedPivot.Input => eligible q.1 q.2)
    (encPair G U) B := eligibleBy_poly safe_poly

theorem pick_poly : ComputableInPolyTime (fun q : Context × CNF Nat => pick q.1 q.2)
    (encPair G C) (encOption N) := pickBy_poly safe_poly

theorem step_poly : ComputableInPolyTime (fun q : Context × CNF Nat => step q.1 q.2)
    (encPair G C) C := stepBy_poly safe_poly

theorem peel_bits_bound (ctx : Context) (f : CNF Nat) (n : Nat) :
    (C ((step ctx)^[n] f)).length ≤ (C f).length := peelBy_bits_bound safe ctx f n

theorem peel_poly : ComputableInPolyTime (fun q : Context × CNF Nat => peel q.1 q.2)
    (encPair G C) C := peelBy_poly safe_poly

theorem reduceCore_poly : ComputableInPolyTime (fun q : Plan × Closed => reduceCore q.1 q.2)
    (encPair PlanEnc AN) AN := by
  let core := snd PlanEnc AN
  let board := core.fst'
  let seeds := deltaSeeds_poly.comp (fst PlanEnc AN)
  let args := (board.prod seeds).prod core.snd'
  exact board.prod (peel_poly.comp args)

attribute [local irreducible] observe reduceCore prepare in
theorem prepare_poly : ComputableInPolyTime (fun q : Plan × Closed => prepare q.1 q.2)
    (encPair PlanEnc AN) AN := by
  let plan := fst PlanEnc AN
  let smaller := reduceCore_poly.comp (plan.prod observe_poly)
  exact (observe_poly.comp (plan.prod smaller)).of_enc_eq (fun q => by rw [prepare]; rfl)

attribute [local irreducible] solveClosed prepare splitCore Boundary.solveSplit in
theorem solveClosed_poly : ComputableInPolyTime (fun q : Plan × Closed => solveClosed q.1 q.2)
    (encPair PlanEnc AN) O := by
  let plan := fst PlanEnc AN
  let pieces := splitCore_poly.comp (plan.prod prepare_poly)
  exact (solveSplitPrepared_poly.comp (plan.prod pieces)).of_enc_eq (fun q => by rw [solveClosed]; rfl)

attribute [local irreducible] solvePlan solveClosed closeCore in
theorem solvePlan_poly : ComputableInPolyTime solvePlan PlanEnc O := by
  let branch := (snd C (encPair Posts PS)).snd'
  have empty : ComputableInPolyTime (List.isEmpty (α := Keys)) PS B := by fun_prop
  let closed := closeCore_poly.comp (fst C (encPair Posts PS))
  let ask := solveClosed_poly.comp ((id' (encIn := PlanEnc)).prod closed)
  exact ((empty.comp branch).ite (const (some false)) ask).of_enc_eq (fun q => by rw [solvePlan]; rfl)

attribute [local irreducible] run solvePlan makePlan in
theorem run_poly : ComputableInPolyTime run Q O := by
  let program := (valid_poly.comp (fst E R)).ite (solvePlan_poly.comp makePlan_poly) (const none)
  exact program.of_enc_eq (fun q => by rw [run]; rfl)

theorem runCNF_poly : ComputableInPolyTime runCNF (encPair C R) O := by
  let I := encPair C R
  let prep := fromCNF_poly.comp (fst C R)
  let query := (snd I E).prod (fst I E).snd'
  let ask := run_poly.comp query
  apply (optionElimWithInput (body := fun (q : CNF Nat × Pins) (inst : Instance) => run (inst,q.2))
    prep (const none) ask).of_enc_eq
  intro q
  simp only [runCNF,Function.comp_apply]
  cases fromCNF q.1 <;> rfl

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

