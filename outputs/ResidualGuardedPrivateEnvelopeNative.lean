import ResidualGuardedPrivateEnvelope
import ResidualGuardedLayerQuotientRecoveryNative
import ResidualProjectedPinsSharedOracleNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Block Query)
open ParallelBinaryPivotPackets (SplitRow)
open GuardImplicationTable (Oracle encOracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 600000
set_option maxRecDepth 22000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R R
private abbrev T := encList D
private abbrev O := encOracle
private abbrev Cut := encPair C K
private abbrev PinsQuery := encPair O R
private abbrev Guarded := encPair O T
private abbrev Trial := encPair T (encPair C R)
private abbrev P := encPair T C
private abbrev Stage := encPair P C
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C

attribute [local irreducible] ProjectedPins.Shared.compatible in
theorem pins_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => ProjectedPins.Shared.check p.1 p.2) PinsQuery B := by
  let Outer := encPair PinsQuery L
  let env := fst Outer L
  let args := env.fst'.fst'.prod (env.snd'.prod (snd Outer L))
  let test := ProjectedPins.Shared.compatible_poly.comp args
  let each := allWithInput
    (test := fun (p : (Oracle × Clause Nat) × Literal Nat) r =>
      ProjectedPins.Shared.compatible p.1.1 p.2 r) (fst PinsQuery L).snd' test
  let allPairs := allWithInput
    (test := fun (p : Oracle × Clause Nat) l => p.2.all (ProjectedPins.Shared.compatible p.1 l))
    (snd O R) each
  exact bool_and' (bool_not.comp (fst O R).fst') allPairs

attribute [local irreducible] ProjectedPins.Shared.check in
theorem unavoidable_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => unavoidable p.1 p.2) PinsQuery B := by
  let literal := cons' (snd PinsQuery L) (const (encOut := R) [])
  let pair := (fst PinsQuery L).fst'.prod literal
  exact allWithInput
    (test := fun (p : Oracle × Clause Nat) (l : Literal Nat) => !ProjectedPins.Shared.check p.1 [l])
    (snd O R) (bool_not.comp (pins_poly.comp pair))

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

attribute [local irreducible] ProjectedPins.Shared.check in
theorem possible_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => possible p.1 p.2) PinsQuery B :=
  pins_poly.comp ((fst O R).prod ((map negate_poly).comp (snd O R)))

attribute [local irreducible] unavoidable in
theorem must_rows_poly :
    ComputableInPolyTime (fun p : Oracle × Block => mustRows p.1 p.2) Guarded C := by
  let pack := (fst Guarded D).fst'.prod (snd Guarded D).fst'
  let keep := filterWithInput (test := fun (p : Oracle × Block) (r : SplitRow) => unavoidable p.1 r.1)
    (snd O T) (unavoidable_poly.comp pack)
  exact (map (snd R R)).comp keep

attribute [local irreducible] possible in
theorem may_rows_poly :
    ComputableInPolyTime (fun p : Oracle × Block => mayRows p.1 p.2) Guarded C := by
  let pack := (fst Guarded D).fst'.prod (snd Guarded D).fst'
  let keep := filterWithInput (test := fun (p : Oracle × Block) (r : SplitRow) => possible p.1 r.1)
    (snd O T) (possible_poly.comp pack)
  exact (map (snd R R)).comp keep

theorem assume_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => assume p.1 p.2) (encPair C R) C :=
  listAppend' (AffineCertificate.assumptions_poly.comp (snd C R)) (fst C R)

attribute [local irreducible] assume mustRows build TwoSAT.solve in
theorem refuted_poly :
    ComputableInPolyTime (fun p : Block × (CNF Nat × Clause Nat) => refuted p.1 p.2.1 p.2.2) Trial B := by
  let g := assume_poly.comp (snd T (encPair C R))
  let args := (GuardImplicationTable.build_poly.comp g).prod (fst T (encPair C R))
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (must_rows_poly.comp args))

attribute [local irreducible] assume mayRows build TwoSAT.solve in
theorem certifies_poly :
    ComputableInPolyTime (fun p : Block × (CNF Nat × Clause Nat) => certifies p.1 p.2.1 p.2.2) Trial B := by
  let g := assume_poly.comp (snd T (encPair C R))
  let args := (GuardImplicationTable.build_poly.comp g).prod (fst T (encPair C R))
  exact bool_and' (TwoSAT.computableInPolyTime_solve.comp g)
    (TwoSAT.computableInPolyTime_solve.comp (may_rows_poly.comp args))

theorem pool_poly : ComputableInPolyTime pool Cut C :=
  GuardPrivate.catalog_poly.comp (snd C K)

theorem work_poly : ComputableInPolyTime work Cut P := GuardComponents.splitRows_poly.prod pool_poly

attribute [local irreducible] refuted in
theorem step_poly : ComputableInPolyTime (fun p : Work × CNF Nat => step p.1 p.2) Stage C := by
  let env := fst Stage R
  let row := snd Stage R
  let args := env.fst'.fst'.prod (env.snd'.prod row)
  let test := bool_or' (contains env.snd' row) (refuted_poly.comp args)
  exact filterWithInput (test := fun (p : Work × CNF Nat) (r : Clause Nat) =>
    p.2.contains r || refuted p.1.1 p.2 r) (fst P C).snd' test

attribute [local irreducible] work pool step in
theorem close_poly : ComputableInPolyTime close Cut C :=
  iterateWith (par := work) (step := step) work_poly ((length_list R).comp pool_poly) (const ([] : CNF Nat))
    step_poly pool_poly.polyBounded_length
    (fun q i _ => length_encList_sublist R (rounds_sublist q i))

attribute [local irreducible] close pool certifies TwoSAT.solve in
theorem run_poly : ComputableInPolyTime run Cut Verdict := by
  let Pack := encPair (encPair T C) C
  let data := (GuardComponents.splitRows_poly.prod close_poly).prod pool_poly
  let env := fst Pack R
  let args := env.fst'.fst'.prod (env.fst'.snd'.prod (snd Pack R))
  let offer := anyWithInput (test := fun (p : (Block × CNF Nat) × CNF Nat) (r : Clause Nat) =>
    certifies p.1.1 p.1.2 r) (snd (encPair T C) C) (certifies_poly.comp args)
  let dead := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (fst (encPair T C) C).snd')
  exact (ite' dead (const (some false)) (ite' offer (const (some true)) (const none))).comp data

attribute [local irreducible] run in
theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let rows := (map (snd R R)).comp GuardComponents.splitRows_poly
  exact ite' (GuardedPrivateBinaryPackets.narrow_poly.comp rows) run_poly (const none)

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate GuardedLayerCut.QuotientRecovery.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let run_ := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) GuardedLayerCut.QuotientRecovery.solve_with_poly
    ((optionSome B).comp (snd Task B))
  exact run_.of_enc_eq (fun p => by cases h : locate p.2 <;> simp [solveWith,h,Function.comp_apply])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict :=
  solve_with_poly.comp (CheckedBinaryInterface.budget_poly.prod id')

end CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope
